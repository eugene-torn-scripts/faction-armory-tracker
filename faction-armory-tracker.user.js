// ==UserScript==
// @name         Faction Armory Tracker
// @namespace    https://github.com/eugene-torn-scripts/faction-armory-tracker
// @version      0.3.2
// @description  Tracks per-member faction-armoury deposits and consumption by parsing /faction/news. Current members + ex-members, with per-category breakdown and week / month / custom ranges.
// @author       lannav
// @match        https://www.torn.com/*
// @grant        GM_xmlhttpRequest
// @grant        unsafeWindow
// @connect      api.torn.com
// @license      GPL-3.0-or-later
// ==/UserScript==

/*
 * Faction Armory Tracker
 * Copyright (C) 2026 lannav
 *
 * This program is free software: you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU General Public License for more details: https://www.gnu.org/licenses/gpl-3.0.html
 *
 * Source: https://github.com/eugene-torn-scripts/faction-armory-tracker
 */

/* eslint-disable no-undef */

(function () {
    "use strict";

    // ════════════════════════════════════════════════════════════
    //  CONSTANTS & CONFIG
    // ════════════════════════════════════════════════════════════

    const VERSION = "0.3.2";

    const API_BASE = "https://api.torn.com/v2";
    // Torn API rate limit is 100/min. 750 ms between calls gives ~80/min
    // with headroom for other tabs / other scripts sharing the same key.
    const API_DELAY_MS = 750;
    // When the API replies with error code 5 ("Too many requests") we pause
    // the whole queue for this long before retrying. 60 s matches Torn's
    // per-minute window — any shorter and the retry can 429 again.
    const RATE_LIMIT_COOLDOWN_MS = 60_000;
    const RATE_LIMIT_ERROR_CODE = 5;

    const LS = {
        apiKey:   "fat_apiKey",
        settings: "fat_settings",
        cursor:   "fat_cursor",   // per-category committed highest-seen timestamp
        progress: "fat_progress", // per-category mid-sync checkpoint (survives rate-limit aborts)
    };
    // Reuse SPA's key on desktop so the user doesn't re-enter it.
    const SPA_LS_APIKEY = "spa_apiKey";

    const DB_NAME    = "FactionArmoryTracker";
    const DB_VERSION = 1;

    // News pages are 100 items deep; we pull until we hit cursor or empty.
    // Hard cap stops runaway backfills on very active factions during first sync.
    const MAX_PAGES_PER_SYNC = 200;

    // Items catalog refreshes weekly — new items are rare, list is static-ish.
    const ITEMS_CACHE_TTL_MS = 7 * 24 * 60 * 60 * 1000;
    // Market prices refresh hourly — close enough for lifetime-value estimates
    // without hammering the API. User can force-refresh in Settings.
    const PRICES_CACHE_TTL_MS = 60 * 60 * 1000;

    // Armoury tab categories, matching the in-game UI ordering.
    const CATEGORIES = [
        "weapons", "armor", "temporary", "medical", "consumables",
        "drugs", "boosters", "utilities", "loot", "points",
    ];
    const CATEGORY_LABEL = {
        weapons: "Weapons", armor: "Armor", temporary: "Temporary",
        medical: "Medical", consumables: "Consumables", drugs: "Drugs",
        boosters: "Boosters", utilities: "Utilities", loot: "Loot",
        points: "Points",
    };

    // Map Torn `type` field → armoury tab. Items not in the table fall
    // through to "utilities" as the catch-all bin (matches in-game default
    // for miscellany like tools, materials, unused, etc.).
    const TYPE_TO_CATEGORY = {
        "Primary":     "weapons",
        "Secondary":   "weapons",
        "Melee":       "weapons",
        "Defensive":   "armor",
        "Temporary":   "temporary",
        "Medical":     "medical",
        "Drug":        "drugs",
        "Booster":     "boosters",
        "Energy Drink":"consumables",
        "Alcohol":     "consumables",
        "Candy":       "consumables",
        "Supply Pack": "consumables",
        "Flower":      "loot",
        "Plushie":     "loot",
        "Collectible": "loot",
        "Jewelry":     "loot",
        "Artifact":    "loot",
        "Book":        "loot",
        "Other":       "utilities",
        "Tool":        "utilities",
        "Material":    "utilities",
        "Enhancer":    "utilities",
        "Clothing":    "utilities",
        "Special":     "utilities",
        "Virus":       "utilities",
        "Car":         "utilities",
        "Unused":      "utilities",
    };

    const DEFAULT_SETTINGS = {
        pollIntervalSeconds: 120,
        // Time range preset for the main view. "custom" uses fromTs/toTs below.
        range: "month",          // "week" | "month" | "all" | "custom"
        customFromTs: 0,
        customToTs: 0,
        excludeCategories: [],   // list of category keys to omit from totals
        // Whether "took from armoury to own stash" counts as consumption.
        // Default false because the item still technically belongs to the
        // faction's members collectively — only "used" is truly consumed.
        countTookAsConsumed: false,
    };

    // Only these two news categories concern the armoury. Fetched separately
    // because each supports a single `cat` at a time in /faction/news.
    const NEWS_CATEGORIES = ["armoryDeposit", "armoryAction"];

    // Action verbs derived from /faction/news text (verified against live
    // data 2026-04-20, see parser regexes below). `kind` drives $ accounting:
    //   deposit          → +item market × qty
    //   consume          → -item market × qty
    //   consume_optional → -$ only when settings.countTookAsConsumed is on
    //   loan / loan_return → always $0 (items stay in faction ownership)
    //   fill             → always $0 (pack open / blood bag refill —
    //                                 value already counted on pack deposit)
    const ACTION_KIND = {
        deposit:   "deposit",
        used:      "consume",
        loaned:    "loan",
        returned:  "loan_return",
        retrieved: "loan_return",
        filled:    "fill",
        opened:    "fill",
        took:      "consume_optional",
        gave:      "consume_optional",
    };

    const IS_PDA = typeof PDA_httpGet === "function";
    const GM_XHR = (typeof GM_xmlhttpRequest !== "undefined") ? GM_xmlhttpRequest : null;

    // ════════════════════════════════════════════════════════════
    //  UTILITIES
    // ════════════════════════════════════════════════════════════

    const fmt = {
        money(n) {
            if (n == null || !isFinite(n)) return "$0";
            const a = Math.abs(n);
            const s = a >= 1e9 ? (a / 1e9).toFixed(2) + "B"
                : a >= 1e6 ? (a / 1e6).toFixed(2) + "M"
                : a >= 1e3 ? (a / 1e3).toFixed(1) + "K"
                : Math.round(a).toLocaleString();
            return (n < 0 ? "-$" : "$") + s;
        },
        moneyFull(n) { return (n < 0 ? "-" : "") + "$" + Math.abs(Math.round(n)).toLocaleString(); },
        num(n) { return n == null ? "" : Number(n).toLocaleString(); },
        shortDate(ts) { return new Date(ts * 1000).toLocaleDateString(); },
        dateTime(ts) {
            const d = new Date(ts * 1000);
            return d.toLocaleDateString() + " " + d.toLocaleTimeString();
        },
    };

    const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
    const nowSec = () => Math.floor(Date.now() / 1000);

    function rangeBounds(settings) {
        const now = nowSec();
        if (settings.range === "week")   return { from: now - 7 * 86400,  to: now };
        if (settings.range === "month")  return { from: now - 30 * 86400, to: now };
        if (settings.range === "custom") return { from: settings.customFromTs || 0, to: settings.customToTs || now };
        return { from: 0, to: now };
    }

    // ════════════════════════════════════════════════════════════
    //  INDEXED-DB WRAPPER
    //  Stores:
    //    events   — parsed armoury news entries, keyed by news id
    //    items    — Torn item catalog (id → name, type, category, market)
    //    members  — per-user metadata (name, first_seen, last_seen, inFaction)
    //    meta     — scalar cache entries (lastItemsSync, factionId, etc.)
    // ════════════════════════════════════════════════════════════

    class Database {
        constructor() { this.db = null; }

        open() {
            return new Promise((resolve, reject) => {
                const req = indexedDB.open(DB_NAME, DB_VERSION);
                req.onupgradeneeded = (e) => {
                    const db = e.target.result;
                    if (!db.objectStoreNames.contains("events")) {
                        const s = db.createObjectStore("events", { keyPath: "id" });
                        s.createIndex("timestamp", "timestamp");
                        s.createIndex("userId", "userId");
                        s.createIndex("category", "category");
                    }
                    if (!db.objectStoreNames.contains("items")) {
                        db.createObjectStore("items", { keyPath: "id" });
                    }
                    if (!db.objectStoreNames.contains("members")) {
                        db.createObjectStore("members", { keyPath: "id" });
                    }
                    if (!db.objectStoreNames.contains("meta")) {
                        db.createObjectStore("meta", { keyPath: "key" });
                    }
                };
                req.onsuccess = (e) => { this.db = e.target.result; resolve(); };
                req.onerror = (e) => reject(e.target.error);
            });
        }

        _store(name, mode = "readonly") {
            return this.db.transaction(name, mode).objectStore(name);
        }

        put(store, data) {
            return new Promise((resolve, reject) => {
                const r = this._store(store, "readwrite").put(data);
                r.onsuccess = () => resolve();
                r.onerror = (e) => reject(e.target.error);
            });
        }

        putBatch(store, rows) {
            if (!rows || rows.length === 0) return Promise.resolve();
            return new Promise((resolve, reject) => {
                const tx = this.db.transaction(store, "readwrite");
                const s = tx.objectStore(store);
                for (const r of rows) s.put(r);
                tx.oncomplete = () => resolve();
                tx.onerror = (e) => reject(e.target.error);
            });
        }

        get(store, key) {
            return new Promise((resolve, reject) => {
                const r = this._store(store).get(key);
                r.onsuccess = () => resolve(r.result);
                r.onerror = (e) => reject(e.target.error);
            });
        }

        getAll(store) {
            return new Promise((resolve, reject) => {
                const r = this._store(store).getAll();
                r.onsuccess = () => resolve(r.result);
                r.onerror = (e) => reject(e.target.error);
            });
        }

        getAllByIndex(store, indexName, range) {
            return new Promise((resolve, reject) => {
                const r = this._store(store).index(indexName).getAll(range);
                r.onsuccess = () => resolve(r.result);
                r.onerror = (e) => reject(e.target.error);
            });
        }

        clear(store) {
            return new Promise((resolve, reject) => {
                const r = this._store(store, "readwrite").clear();
                r.onsuccess = () => resolve();
                r.onerror = (e) => reject(e.target.error);
            });
        }

        async setMeta(key, value) { return this.put("meta", { key, value }); }
        async getMeta(key) {
            const r = await this.get("meta", key);
            return r ? r.value : undefined;
        }
    }

    // ════════════════════════════════════════════════════════════
    //  KEY RESOLVER — reuse SPA's key on desktop if present, else ours.
    //  PDA injects the user's key via a template placeholder at load time.
    // ════════════════════════════════════════════════════════════

    const KeyResolver = {
        resolveTornKey() {
            const PDA_KEY = "###PDA-APIKEY###";
            const PLACEHOLDER = "###" + "PDA-APIKEY" + "###";
            if (PDA_KEY !== PLACEHOLDER && /^[A-Za-z0-9]{16}$/.test(PDA_KEY)) return PDA_KEY;
            const own = (localStorage.getItem(LS.apiKey) || "").trim();
            if (/^[A-Za-z0-9]{16}$/.test(own)) return own;
            const spa = (localStorage.getItem(SPA_LS_APIKEY) || "").trim();
            if (/^[A-Za-z0-9]{16}$/.test(spa)) return spa;
            return "";
        },
        saveKey(key) {
            const t = (key || "").trim();
            if (!/^[A-Za-z0-9]{16}$/.test(t)) throw new Error("Torn API key must be 16 alphanumeric characters");
            localStorage.setItem(LS.apiKey, t);
        },
    };

    // ════════════════════════════════════════════════════════════
    //  API CLIENT — shared rate-limit queue across all call sites
    //  so multiple features (news / items / members / market) can't
    //  burst past the 100 req/min ceiling together.
    // ════════════════════════════════════════════════════════════

    class TornAPI {
        constructor(key) {
            this.key = key;
            this._queue = Promise.resolve();
            this._lastReq = 0;
            // Optional hook: fn({ type: "cooldown"|"resume", remainingMs })
            // used by the UI to show "rate-limited, waiting Xs…" status.
            this.onRateLimit = null;
        }
        setKey(k) { this.key = k; }

        _enqueue(fn) {
            const next = this._queue.then(async () => {
                const wait = API_DELAY_MS - (Date.now() - this._lastReq);
                if (wait > 0) await sleep(wait);
                this._lastReq = Date.now();
                return fn();
            });
            // Don't let a rejection poison subsequent calls.
            this._queue = next.catch(() => {});
            return next;
        }

        async _getJson(url) {
            if (GM_XHR) {
                return new Promise((resolve, reject) => {
                    GM_XHR({
                        method: "GET",
                        url,
                        onload: (res) => {
                            try { resolve(JSON.parse(res.responseText)); }
                            catch (e) { reject(e); }
                        },
                        onerror: () => reject(new Error("network error")),
                        ontimeout: () => reject(new Error("timeout")),
                    });
                });
            }
            const res = await fetch(url);
            return res.json();
        }

        async get(path, params = {}) {
            return this._enqueue(async () => {
                const url = new URL(API_BASE + path);
                for (const [k, v] of Object.entries(params)) {
                    if (v !== undefined && v !== null && v !== "") url.searchParams.set(k, v);
                }
                url.searchParams.set("key", this.key);
                // Retry loop for rate limiting. The whole queue is blocked
                // during the cooldown (we're inside _enqueue) which is what
                // we want — no point firing more calls that will also 429.
                while (true) {
                    const data = await this._getJson(url.toString());
                    if (data && data.error && data.error.code === RATE_LIMIT_ERROR_CODE) {
                        this.onRateLimit?.({ type: "cooldown", remainingMs: RATE_LIMIT_COOLDOWN_MS });
                        await sleep(RATE_LIMIT_COOLDOWN_MS);
                        this.onRateLimit?.({ type: "resume" });
                        continue;
                    }
                    if (data && data.error) throw new Error(`${data.error.code}: ${data.error.error}`);
                    return data;
                }
            });
        }
    }

    // ════════════════════════════════════════════════════════════
    //  NEWS PARSER
    //  Torn /faction/news entries for armoury categories arrive as HTML
    //  with ONE anchor (the acting player). Item names are plain text
    //  with no anchor — looked up against the item catalog by name.
    //
    //  Live samples drive every regex below (dumped 2026-04-20):
    //    armoryDeposit
    //      "<a>X</a> deposited Nx <Item>"
    //      "<a>X</a> opened a <Pack> and gained Nx <Item> which has
    //          been placed in the armory"
    //    armoryAction
    //      "<a>X</a> used one of the faction's <Item> items"
    //      "<a>X</a> loaned Nx <Item> to <target> from the faction armory"
    //      "<a>X</a> returned Nx <Item>"
    //      "<a>X</a> retrieved Nx <Item> from <target>"
    //      "<a>X</a> filled one of the faction's <Source>
    //          to create a <Output>"
    //
    //  Defensive patterns for verbs not seen in the sample but known
    //  from the game (gave / took) are included for future-proofing.
    // ════════════════════════════════════════════════════════════

    class NewsParser {
        static userIdFromHref(href) {
            if (!href) return null;
            const m = /XID=(\d+)/.exec(href);
            return m ? m[1] : null;
        }

        static _build(base, action, quantity, itemName, extra = {}) {
            return {
                ...base,
                action,
                kind: ACTION_KIND[action] || "unknown",
                quantity,
                itemName: itemName ? itemName.trim() : null,
                itemId: null,       // resolved by Collector via catalog
                category: null,     // resolved by Collector via catalog
                ...extra,
            };
        }

        static parse(newsItem) {
            const doc = document.implementation.createHTMLDocument("");
            doc.body.innerHTML = newsItem.text || "";
            const firstAnchor = doc.body.querySelector("a");
            const userId = firstAnchor ? this.userIdFromHref(firstAnchor.getAttribute("href")) : null;
            const userName = firstAnchor ? firstAnchor.textContent.trim() : null;
            const text = doc.body.textContent || "";

            const base = {
                id: String(newsItem.id),
                timestamp: Number(newsItem.timestamp) || 0,
                rawText: text,
                userId,
                userName,
            };

            let m;

            // "opened a <Pack> and gained <N>x <Item> which has been placed in the armory"
            // Tested first because it also contains "gained" which is
            // specific to this verb. $0 impact — the pack's value was
            // already counted when it was originally deposited.
            m = /\bopened a\s+(.+?)\s+and gained\s+(\d+)x\s+(.+?)\s+which has been placed in the armory\b/i.exec(text);
            if (m) {
                return this._build(base, "opened", parseInt(m[2], 10), m[3],
                    { sourceItemName: m[1].trim() });
            }

            // "deposited <N>x <Item>"
            m = /\bdeposited\s+(\d+)x\s+(.+?)\s*$/i.exec(text);
            if (m) return this._build(base, "deposit", parseInt(m[1], 10), m[2]);

            // "deposited <N> points" — seen on some factions for point-bank
            // contributions. No item anchor, no x-qty.
            m = /\bdeposited\s+(\d+)\s+points?\b/i.exec(text);
            if (m) return this._build(base, "deposit", parseInt(m[1], 10), "Points",
                { overrideCategory: "points" });

            // "used one of the faction's <Item> items" — qty always 1
            m = /\bused one of the faction's\s+(.+?)\s+items?\b/i.exec(text);
            if (m) return this._build(base, "used", 1, m[1]);

            // "filled one of the faction's <Source> to create a <Output>"
            m = /\bfilled one of the faction's\s+(.+?)\s+to create a\s+(.+?)\s*$/i.exec(text);
            if (m) return this._build(base, "filled", 1, m[1],
                { sourceItemName: m[1].trim(), outputItemName: m[2].trim() });

            // "loaned <N>x <Item> to <target> from the faction armory"
            m = /\bloaned\s+(\d+)x\s+(.+?)\s+to\s+.+?\s+from the faction armo[u]?ry\b/i.exec(text);
            if (m) return this._build(base, "loaned", parseInt(m[1], 10), m[2]);

            // "retrieved <N>x <Item> from <target>"
            m = /\bretrieved\s+(\d+)x\s+(.+?)\s+from\s+.+?\s*$/i.exec(text);
            if (m) return this._build(base, "retrieved", parseInt(m[1], 10), m[2]);

            // "returned <N>x <Item>" (member returning a loan)
            m = /\breturned\s+(\d+)x\s+(.+?)\s*$/i.exec(text);
            if (m) return this._build(base, "returned", parseInt(m[1], 10), m[2]);

            // Defensive: "gave <N>x <Item> to <target>"
            m = /\bgave\s+(\d+)x\s+(.+?)\s+to\s+.+?\s*$/i.exec(text);
            if (m) return this._build(base, "gave", parseInt(m[1], 10), m[2]);

            // Defensive: "took <N>x <Item> from the faction armo[u]ry"
            m = /\btook\s+(\d+)x\s+(.+?)\s+from the faction armo[u]?ry\b/i.exec(text);
            if (m) return this._build(base, "took", parseInt(m[1], 10), m[2]);

            return null;
        }
    }

    // ════════════════════════════════════════════════════════════
    //  COLLECTOR — maintains a per-category interval [lowest, highest]
    //  of fully-ingested timestamps. Each sync runs two passes:
    //    1. forward  — catch up from cursor.highest to now
    //    2. backfill — extend cursor.lowest back to the viewing range
    //  Expanding the range (e.g. 7d → 30d) triggers a fresh back-fill
    //  that fetches only the previously-missing span, not everything.
    //  Both passes checkpoint per-page so rate-limit / reload aborts
    //  never re-ingest pages already stored.
    // ════════════════════════════════════════════════════════════

    const CURSOR_MAX = Number.MAX_SAFE_INTEGER;
    function emptyCursor() { return { highest: 0, lowest: CURSOR_MAX }; }

    class Collector {
        constructor(api, db, catalog) {
            this.api = api;
            this.db = db;
            this.catalog = catalog;
            this.running = false;
            this.unparsed = []; // in-memory debug buffer — don't persist
        }

        // Enrich a parsed event with itemId / category from the catalog.
        // Returns the same row mutated in place. If the item name isn't in
        // the catalog (new item, typo, etc.) we still store the event with
        // null itemId so the aggregator can at least surface it by name.
        _enrich(row) {
            if (row.overrideCategory) {
                row.category = row.overrideCategory;
                return row;
            }
            const hit = this.catalog?.getItemByName?.(row.itemName);
            if (hit) {
                row.itemId = hit.id;
                row.category = hit.category;
                // Cache a unit $ at parse time so consumption at a later
                // date doesn't get re-valued with a fresh market price.
                // (Market prices on /torn/items still update over time —
                //  this just pins the per-event value to the first lookup.)
                row.unitValue = hit.marketValue;
            } else {
                row.category = "utilities";
                row.unitValue = 0;
            }
            return row;
        }

        // Read cursor with migration from v0.1.0 shape (single number → highest).
        _readCursor() {
            try {
                const raw = JSON.parse(localStorage.getItem(LS.cursor)) || {};
                const out = {};
                for (const [k, v] of Object.entries(raw)) {
                    if (typeof v === "number") {
                        out[k] = { highest: v, lowest: CURSOR_MAX };
                    } else if (v && typeof v === "object") {
                        out[k] = {
                            highest: Number(v.highest) || 0,
                            lowest: Number.isFinite(v.lowest) ? Number(v.lowest) : CURSOR_MAX,
                        };
                    } else {
                        out[k] = emptyCursor();
                    }
                }
                return out;
            } catch { return {}; }
        }
        _writeCursor(c) { localStorage.setItem(LS.cursor, JSON.stringify(c)); }

        _readProgress() {
            try { return JSON.parse(localStorage.getItem(LS.progress)) || {}; }
            catch { return {}; }
        }
        _writeProgress(p) {
            if (!p || Object.keys(p).length === 0) localStorage.removeItem(LS.progress);
            else localStorage.setItem(LS.progress, JSON.stringify(p));
        }

        // Walk one descending pass bounded by [fromTs, toTs]. Stores events,
        // checkpoints progress, returns the oldest timestamp successfully
        // ingested (for cursor.lowest updates) and whether the pass completed.
        async _runPass({ cat, mode, fromTs, toTs, resume, totals, onProgress }) {
            const initialToTs = resume && resume.mode === mode ? resume.toTs : toTs;
            const initialOldest = resume && resume.mode === mode
                ? (resume.oldestSeen ?? toTs)
                : toTs;

            let cursorToTs = initialToTs;
            let oldestSeen = initialOldest;
            let pages = 0;
            let completed = false;

            while (pages < MAX_PAGES_PER_SYNC) {
                const params = { cat, limit: 100, sort: "DESC", striptags: "false" };
                if (cursorToTs != null && cursorToTs !== CURSOR_MAX) params.to = cursorToTs;
                if (fromTs > 0) params.from = fromTs;

                const res = await this.api.get("/faction/news", params);
                const news = (res && res.news) || [];
                if (news.length === 0) { completed = true; break; }
                totals.fetched += news.length;

                const rows = [];
                for (const n of news) {
                    const parsed = NewsParser.parse(n);
                    if (!parsed) {
                        totals.unparsed += 1;
                        if (this.unparsed.length < 50) this.unparsed.push(n.text || "");
                        continue;
                    }
                    parsed.newsCat = cat;
                    rows.push(this._enrich(parsed));
                }
                await this.db.putBatch("events", rows);
                totals.stored += rows.length;

                const oldest = news[news.length - 1].timestamp;
                if (oldest < oldestSeen) oldestSeen = oldest;

                onProgress?.({
                    cat, mode, pages: pages + 1, totals,
                    fromTs, toTs, oldestSeen,
                });

                // Step past the oldest we got. The API won't return events
                // older than `from`, so the next empty response (above) is
                // the authoritative signal that we've covered the range.
                // We deliberately don't short-circuit on `oldest <= fromTs`
                // because multiple events can share the same timestamp and
                // that would risk missing ones past the first 100.
                cursorToTs = oldest - 1;
                if (cursorToTs < fromTs) { completed = true; break; }

                // Checkpoint before the next request.
                const progress = this._readProgress();
                progress[cat] = { mode, fromTs, toTs: cursorToTs, oldestSeen };
                this._writeProgress(progress);

                pages += 1;
            }

            // Clear this category's progress on completion; keep it (with
            // updated toTs) if we bailed via MAX_PAGES so the next click
            // continues instead of restarting the pass.
            if (completed) {
                const progress = this._readProgress();
                delete progress[cat];
                this._writeProgress(progress);
            }
            return { completed, oldestSeen, pages };
        }

        // rangeFromTs = lower time bound of the current viewing range.
        // Forward pass always runs (tiny after the first time). Back-fill
        // runs only if rangeFromTs < cursor.lowest — i.e. the user is
        // asking about events older than what we've already pulled.
        async syncOnce({ onProgress, rangeFromTs = 0 } = {}) {
            if (this.running) return { skipped: true };
            this.running = true;
            const cursor = this._readCursor();
            const totals = { fetched: 0, stored: 0, unparsed: 0 };
            const now = nowSec();
            try {
                for (const cat of NEWS_CATEGORIES) {
                    if (!cursor[cat]) cursor[cat] = emptyCursor();
                    const cur = cursor[cat];
                    const progressAll = this._readProgress();
                    const resume = progressAll[cat];

                    // -------- FORWARD PASS --------
                    // Covers (cur.highest, now]. On first-ever sync, lower
                    // bound is rangeFromTs so we don't pull beyond the user's
                    // current viewing range — a later back-fill extends history
                    // when the range is widened.
                    const forwardFrom = cur.highest > 0
                        ? cur.highest + 1
                        : Math.max(rangeFromTs, 1);
                    const needForward = forwardFrom <= now
                        && (cur.highest < now || (resume && resume.mode === "forward"));
                    if (needForward) {
                        const r = await this._runPass({
                            cat, mode: "forward",
                            fromTs: forwardFrom, toTs: now,
                            resume: resume && resume.mode === "forward" ? resume : null,
                            totals, onProgress,
                        });
                        if (r.completed) {
                            cur.highest = now;
                            if (r.oldestSeen < cur.lowest) cur.lowest = r.oldestSeen;
                            // First-ever forward sync was bounded by rangeFromTs;
                            // record that as lowest so back-fill knows the gap.
                            if (cur.lowest === CURSOR_MAX && forwardFrom > 1) {
                                cur.lowest = forwardFrom;
                            }
                        }
                        cursor[cat] = cur;
                        this._writeCursor(cursor);
                    }

                    // -------- BACK-FILL PASS --------
                    // Re-read progress — forward pass may have cleared or
                    // replaced it. A back-fill resume only applies here.
                    const progressAll2 = this._readProgress();
                    const resume2 = progressAll2[cat];
                    const needBackfill = rangeFromTs > 0 && rangeFromTs < cur.lowest
                        || (resume2 && resume2.mode === "backfill");
                    if (needBackfill) {
                        const targetFrom = resume2 && resume2.mode === "backfill"
                            ? resume2.fromTs
                            : rangeFromTs;
                        const targetTo = cur.lowest > 0 && cur.lowest !== CURSOR_MAX
                            ? cur.lowest - 1
                            : now;
                        if (targetFrom < targetTo) {
                            const r = await this._runPass({
                                cat, mode: "backfill",
                                fromTs: targetFrom, toTs: targetTo,
                                resume: resume2 && resume2.mode === "backfill" ? resume2 : null,
                                totals, onProgress,
                            });
                            if (r.completed) {
                                // We've fully covered [targetFrom, cur.lowest - 1].
                                if (targetFrom < cur.lowest) cur.lowest = targetFrom;
                            } else {
                                // Bailed on MAX_PAGES — advance lowest only to
                                // the oldest page we actually ingested, so the
                                // next call resumes from there.
                                if (r.oldestSeen < cur.lowest) cur.lowest = r.oldestSeen;
                            }
                            cursor[cat] = cur;
                            this._writeCursor(cursor);
                        }
                    }
                }
                return totals;
            } finally {
                this.running = false;
            }
        }
    }

    // ════════════════════════════════════════════════════════════
    //  ITEMS + MEMBERS + PRICES
    // ════════════════════════════════════════════════════════════

    class Catalog {
        constructor(api, db) {
            this.api = api;
            this.db = db;
            this._itemsById = null;
            this._itemsByName = null;
        }

        async loadItemsCached() {
            const lastSync = await this.db.getMeta("lastItemsSync");
            const stale = !lastSync || (Date.now() - lastSync) > ITEMS_CACHE_TTL_MS;
            let rows = await this.db.getAll("items");
            if (stale || rows.length === 0) {
                const data = await this.api.get("/torn/items");
                const items = data && data.items ? data.items : [];
                rows = items.map((it) => ({
                    id: String(it.id),
                    name: it.name,
                    type: it.type,
                    category: TYPE_TO_CATEGORY[it.type] || "utilities",
                    marketValue: Number(it.value?.market_price ?? it.market_value ?? 0) || 0,
                    lastPriceTs: Date.now(),
                }));
                await this.db.clear("items");
                await this.db.putBatch("items", rows);
                await this.db.setMeta("lastItemsSync", Date.now());
            }
            this._itemsById = new Map(rows.map((r) => [r.id, r]));
            // Case-insensitive name map. News text uses the canonical
            // display name so a normalized lookup is enough.
            this._itemsByName = new Map(rows.map((r) => [r.name.toLowerCase(), r]));
            return this._itemsById;
        }

        getItem(id) { return this._itemsById?.get(String(id)) || null; }

        // Resolve by name with plural-fallback. The news text for `filled`
        // pluralizes the source item ("Empty Blood Bags") while the catalog
        // stores singular ("Empty Blood Bag"). Strip trailing 's' if the
        // direct lookup misses — covers most English plurals that matter here.
        getItemByName(name) {
            if (!name || !this._itemsByName) return null;
            const key = name.toLowerCase();
            const hit = this._itemsByName.get(key);
            if (hit) return hit;
            if (key.endsWith("s")) {
                const singular = this._itemsByName.get(key.slice(0, -1));
                if (singular) return singular;
            }
            return null;
        }

        // Refresh market prices for the subset of items we've actually seen
        // in news events. Avoids a large /torn/items refetch when the only
        // thing we need is updated prices.
        async refreshPricesFor(itemIds) {
            if (!itemIds || itemIds.length === 0) return;
            const data = await this.api.get("/torn/items", { cat: undefined });
            const items = data && data.items ? data.items : [];
            const wanted = new Set(itemIds.map(String));
            const rows = items
                .filter((it) => wanted.has(String(it.id)))
                .map((it) => {
                    const prev = this._itemsById?.get(String(it.id)) || {};
                    return {
                        id: String(it.id),
                        name: prev.name || it.name,
                        type: prev.type || it.type,
                        category: prev.category || TYPE_TO_CATEGORY[it.type] || "utilities",
                        marketValue: Number(it.value?.market_price ?? it.market_value ?? 0) || 0,
                        lastPriceTs: Date.now(),
                    };
                });
            await this.db.putBatch("items", rows);
            for (const r of rows) this._itemsById.set(r.id, r);
        }
    }

    class MemberRegistry {
        constructor(api, db) { this.api = api; this.db = db; this._byId = null; }

        async syncCurrent() {
            const data = await this.api.get("/faction/members");
            const members = (data && data.members) || [];
            const now = Date.now();
            const rows = await this.db.getAll("members");
            const byId = new Map(rows.map((m) => [m.id, m]));
            // Mark all known members as "left" first — we'll flip the ones
            // that are still in the response back to "active".
            for (const m of byId.values()) m.inFaction = false;
            for (const m of members) {
                const id = String(m.id);
                const prev = byId.get(id) || {};
                byId.set(id, {
                    id,
                    name: m.name || prev.name || `ID ${id}`,
                    inFaction: true,
                    level: m.level ?? prev.level ?? null,
                    position: m.position ?? prev.position ?? null,
                    lastSeenTs: now,
                    firstSeenTs: prev.firstSeenTs || now,
                    leftTs: null,
                });
            }
            // Anyone flipped to inFaction=false without a leftTs gets one now.
            for (const m of byId.values()) {
                if (!m.inFaction && !m.leftTs) m.leftTs = now;
            }
            await this.db.clear("members");
            await this.db.putBatch("members", Array.from(byId.values()));
            this._byId = byId;
            return byId;
        }

        // Backfill member records for user IDs that appear in news but were
        // never in /faction/members during our observation window (classic
        // ex-member case). Updates both the DB and `_byId` in sync so the
        // render path (which reads `_byId` without awaiting) sees the
        // final state without an intermediate null.
        async upsertFromEvents(events) {
            const rows = await this.db.getAll("members");
            const byId = new Map(rows.map((m) => [m.id, m]));
            const additions = [];
            for (const e of events) {
                if (!e.userId) continue;
                const prev = byId.get(e.userId);
                if (prev) {
                    if (e.userName && (!prev.name || prev.name.startsWith("ID "))) {
                        prev.name = e.userName;
                        additions.push(prev);
                    }
                    continue;
                }
                const row = {
                    id: e.userId,
                    name: e.userName || `ID ${e.userId}`,
                    inFaction: false,
                    level: null,
                    position: null,
                    lastSeenTs: null,
                    firstSeenTs: e.timestamp * 1000,
                    leftTs: null, // unknown
                };
                byId.set(e.userId, row);
                additions.push(row);
            }
            if (additions.length) await this.db.putBatch("members", additions);
            this._byId = byId;
        }

        async getAll() {
            if (this._byId) return this._byId;
            const rows = await this.db.getAll("members");
            this._byId = new Map(rows.map((m) => [m.id, m]));
            return this._byId;
        }
    }

    // ════════════════════════════════════════════════════════════
    //  AGGREGATOR — turn events into per-member rollups filtered by
    //  time range and excluded categories. Pure function over state.
    // ════════════════════════════════════════════════════════════

    const Aggregator = {
        resolveCategory(event) {
            return event.category || "utilities";
        },

        // Unit $ for an event. Prefer the pinned `unitValue` captured at
        // ingest time; fall back to a live catalog lookup (so events
        // stored by an older parser version that didn't pin a value
        // still pick up the current market price).
        _unit(event, catalog) {
            if (typeof event.unitValue === "number") return event.unitValue;
            const it = event.itemId ? catalog.getItem(event.itemId) : null;
            return it?.marketValue || 0;
        },

        // Per-event $ contribution. Positive for deposit, negative for
        // consumption. Events outside the accounted verbs return 0.
        dollarImpact(event, catalog, settings) {
            if (event.category === "points") return 0; // points aren't priced
            const unit = this._unit(event, catalog);
            if (event.kind === "deposit") return unit * event.quantity;
            if (event.kind === "consume") return -1 * unit * event.quantity;
            if (event.kind === "consume_optional") {
                if (!settings.countTookAsConsumed) return 0;
                return -1 * unit * event.quantity;
            }
            return 0;
        },

        // members: Map<id, memberRow>; events: Array; returns sortable rows
        // with { id, name, inFaction, deposited, consumed, net, byCategory }.
        rollup({ events, members, catalog, settings }) {
            const { from, to } = rangeBounds(settings);
            const excluded = new Set(settings.excludeCategories || []);
            const perMember = new Map();

            const ensure = (id) => {
                if (!perMember.has(id)) {
                    const m = members.get(id);
                    perMember.set(id, {
                        id,
                        name: m?.name || `ID ${id}`,
                        inFaction: !!m?.inFaction,
                        leftTs: m?.leftTs || null,
                        deposited: 0,
                        consumed: 0,
                        net: 0,
                        depositCount: 0,
                        consumeCount: 0,
                        byCategory: {}, // { cat: { dep, con, items: { itemId: {name, depQty, conQty, dep$, con$} } } }
                    });
                }
                return perMember.get(id);
            };

            for (const e of events) {
                if (!e.userId) continue;
                if (e.timestamp < from || e.timestamp > to) continue;
                const cat = this.resolveCategory(e, catalog);
                if (excluded.has(cat)) continue;

                const dollars = this.dollarImpact(e, catalog, settings);
                // Skip events with no $ impact (fills, pack opens, loans,
                // returns, optional-consumption when off). They'd otherwise
                // leave phantom 0-qty / $0 rows in the per-member breakdown
                // and confuse readers who expect every row to mean something.
                if (dollars === 0) continue;

                const row = ensure(e.userId);
                if (!row.byCategory[cat]) row.byCategory[cat] = { dep: 0, con: 0, items: {} };
                const bucket = row.byCategory[cat];
                const itemKey = e.itemId || e.itemName || "unknown";
                if (!bucket.items[itemKey]) {
                    bucket.items[itemKey] = {
                        name: e.itemName || "Unknown", depQty: 0, conQty: 0, dep$: 0, con$: 0,
                    };
                }
                const item = bucket.items[itemKey];

                if (dollars > 0) {
                    row.deposited += dollars;
                    row.depositCount += 1;
                    bucket.dep += dollars;
                    item.depQty += e.quantity;
                    item.dep$ += dollars;
                } else {
                    row.consumed += -dollars;
                    row.consumeCount += 1;
                    bucket.con += -dollars;
                    item.conQty += e.quantity;
                    item.con$ += -dollars;
                }
            }
            for (const r of perMember.values()) r.net = r.deposited - r.consumed;
            return Array.from(perMember.values());
        },
    };

    // ════════════════════════════════════════════════════════════
    //  UI — modal panel with tabs. Follows the visual style of the
    //  other scripts in this family (dark, dense, monospace-ish).
    // ════════════════════════════════════════════════════════════

    const UI_CSS = `
#fat-overlay{position:fixed;inset:0;background:rgba(0,0,0,0.6);z-index:2147483646;display:none}
#fat-overlay.fat-open{display:flex;align-items:flex-start;justify-content:center;padding:40px 16px 16px}
#fat-panel{background:#1b1b1b;color:#ddd;border:1px solid #333;border-radius:8px;
    width:min(1100px,100%);max-height:calc(100vh - 56px);display:flex;flex-direction:column;
    font:13px/1.4 system-ui,-apple-system,Segoe UI,sans-serif;box-shadow:0 10px 40px rgba(0,0,0,0.5)}
#fat-panel h2{margin:0;padding:12px 16px;border-bottom:1px solid #333;display:flex;align-items:center;gap:8px;font-size:15px}
#fat-panel .fat-close{margin-left:auto;background:none;border:0;color:#aaa;font-size:20px;cursor:pointer}
#fat-tabs{display:flex;gap:0;border-bottom:1px solid #333;background:#141414}
#fat-tabs button{flex:0 0 auto;padding:10px 16px;background:none;border:0;color:#aaa;cursor:pointer;border-bottom:2px solid transparent;font-size:13px}
#fat-tabs button.fat-active{color:#fff;border-bottom-color:#d68c3d}
#fat-body{flex:1;overflow:auto;padding:12px 16px}
#fat-body table{width:100%;border-collapse:collapse;font-size:12px;color:#ddd}
#fat-body th,#fat-body td{text-align:left;padding:6px 8px;border-bottom:1px solid #2a2a2a;white-space:nowrap;color:#ddd}
#fat-body th{background:#222;color:#bbb;cursor:pointer;user-select:none;position:sticky;top:0}
#fat-body tr.fat-left td{color:#888}
#fat-body tr.fat-left td:first-child::after{content:" — left";color:#c66;font-size:10px}
#fat-body tr.fat-row:hover{background:#242424;cursor:pointer}
.fat-pos{color:#7fd37a}
.fat-neg{color:#e07b7b}
.fat-chip{display:inline-block;padding:2px 8px;border-radius:10px;background:#333;color:#ddd;font-size:11px;margin-right:4px;cursor:pointer;user-select:none}
.fat-chip.fat-off{opacity:0.3;text-decoration:line-through}
.fat-controls{display:flex;gap:10px;align-items:center;margin-bottom:12px;flex-wrap:wrap}
.fat-controls select,.fat-controls input{background:#141414;color:#ddd;border:1px solid #333;padding:4px 6px;border-radius:4px}
.fat-btn{background:#2a2a2a;color:#ddd;border:1px solid #444;padding:6px 12px;border-radius:4px;cursor:pointer}
.fat-btn:hover{background:#333}
.fat-btn.fat-primary{background:#d68c3d;border-color:#d68c3d;color:#111}
.fat-empty{padding:40px;text-align:center;color:#888}
.fat-status{font-size:11px;color:#888;padding:4px 16px;border-top:1px solid #333;background:#141414}
#fat-progress{display:none;padding:6px 16px;border-top:1px solid #333;background:#141414;font-size:11px;color:#bbb}
#fat-progress.fat-visible{display:block}
.fat-bar{position:relative;height:6px;background:#2a2a2a;border-radius:3px;overflow:hidden;margin-bottom:4px}
.fat-bar-fill{position:absolute;top:0;left:0;height:100%;background:linear-gradient(90deg,#d68c3d,#f0a04a);transition:width 0.3s ease}
.fat-bar.fat-indeterminate .fat-bar-fill{width:40%!important;animation:fat-slide 1.4s ease-in-out infinite}
@keyframes fat-slide{0%{transform:translateX(-100%)}100%{transform:translateX(250%)}}
.fat-progress-text{display:flex;gap:12px;flex-wrap:wrap;color:#bbb}
.fat-progress-text b{color:#fff}
.fat-kv{display:grid;grid-template-columns:180px 1fr;gap:8px 16px;margin-bottom:12px}
.fat-kv label{color:#bbb}
.fat-drilldown h3{margin:16px 0 8px;font-size:13px;color:#d68c3d}
.fat-backbtn{background:none;border:0;color:#aaa;cursor:pointer;margin-bottom:8px;font-size:12px}
.fat-backbtn:hover{color:#fff}
`;

    class UI {
        constructor({ db, api, collector, members, catalog, settings }) {
            this.db = db;
            this.api = api;
            this.collector = collector;
            this.members = members;
            this.catalog = catalog;
            this.settings = settings;
            this.activeTab = "overview";
            this.selectedMemberId = null;
            this.sortBy = "net";
            this.sortDir = "desc";
            this.events = [];
            this._el = null;
        }

        inject() {
            if (document.getElementById("fat-style")) return;
            const s = document.createElement("style");
            s.id = "fat-style";
            s.textContent = UI_CSS;
            document.head.appendChild(s);

            const overlay = document.createElement("div");
            overlay.id = "fat-overlay";
            overlay.innerHTML = `
                <div id="fat-panel" role="dialog" aria-modal="true">
                    <h2>
                        Faction Armory Tracker
                        <span style="color:#888;font-size:11px;font-weight:400">v${VERSION}</span>
                        <span style="color:#888;font-size:11px;font-weight:400;margin-left:10px">
                            Like the script? Send a Xanax to
                            <a href="https://www.torn.com/profiles.php?XID=4192025" target="_blank"
                               style="color:#cc3333;text-decoration:none">eugene_s [4192025]</a>
                        </span>
                        <button class="fat-close" aria-label="close">&times;</button>
                    </h2>
                    <div id="fat-tabs">
                        <button data-tab="overview" class="fat-active">Overview</button>
                        <button data-tab="members">Members</button>
                        <button data-tab="settings">Settings</button>
                    </div>
                    <div id="fat-body"></div>
                    <div id="fat-progress">
                        <div class="fat-bar" id="fat-bar"><div class="fat-bar-fill" id="fat-bar-fill"></div></div>
                        <div class="fat-progress-text" id="fat-progress-text"></div>
                    </div>
                    <div class="fat-status" id="fat-status">—</div>
                </div>
            `;
            overlay.addEventListener("click", (e) => { if (e.target === overlay) this.toggle(false); });
            overlay.querySelector(".fat-close").addEventListener("click", () => this.toggle(false));
            overlay.querySelectorAll("#fat-tabs button").forEach((b) => {
                b.addEventListener("click", () => this.switchTab(b.dataset.tab));
            });
            document.body.appendChild(overlay);
            this._el = overlay;
        }

        toggle(open) {
            if (!this._el) return;
            const should = open ?? !this._el.classList.contains("fat-open");
            this._el.classList.toggle("fat-open", should);
            if (should) this.refresh();
        }

        setStatus(text) {
            const el = this._el?.querySelector("#fat-status");
            if (el) el.textContent = text;
        }

        switchTab(tab) {
            this.activeTab = tab;
            this._el.querySelectorAll("#fat-tabs button").forEach((b) => {
                b.classList.toggle("fat-active", b.dataset.tab === tab);
            });
            this.selectedMemberId = null;
            this.render();
        }

        _wireRateLimit() {
            // Surface API-side cooldown in the status bar AND drive a
            // countdown on the progress band, so the 60s pause shows as a
            // draining bar instead of the indeterminate animation freezing.
            this.api.onRateLimit = (ev) => {
                if (ev.type === "cooldown") {
                    const totalMs = ev.remainingMs;
                    const startedAt = Date.now();
                    this._cooldownTimer && clearInterval(this._cooldownTimer);
                    const tick = () => {
                        const left = Math.max(0, totalMs - (Date.now() - startedAt));
                        const secs = Math.ceil(left / 1000);
                        const pct = Math.round(((totalMs - left) / totalMs) * 100);
                        this._showProgress({
                            label: `<span>⏸ <b>Rate-limited</b> by Torn — resuming in <b>${secs}s</b></span>`,
                            pct, indeterminate: false,
                        });
                        this.setStatus(`Rate-limited — resuming in ${secs}s…`);
                        if (left <= 0) clearInterval(this._cooldownTimer);
                    };
                    this._cooldownTimer = setInterval(tick, 250);
                    tick();
                } else if (ev.type === "resume") {
                    this._cooldownTimer && clearInterval(this._cooldownTimer);
                    this.setStatus("Resuming sync…");
                }
            };
        }

        async refresh() {
            if (!this.api.key) {
                this.render(); // renders a "set API key" placeholder in Settings
                return;
            }
            this._wireRateLimit();
            this.setStatus("Loading events…");
            this.events = await this.db.getAll("events");
            await this.catalog.loadItemsCached();
            const membersMap = await this.members.getAll();
            if (membersMap.size === 0) {
                this.setStatus("First run — syncing faction members and news. This can take a minute on large factions…");
                try {
                    await this.members.syncCurrent();
                    await this._runSync();
                } catch (e) {
                    this.setStatus(`Sync failed: ${e.message}`);
                }
            } else {
                // Not first run — still make sure the current viewing range
                // is covered. If user widened the range since last sync,
                // this silently back-fills the gap before rendering.
                this._runSync().catch((e) => this.setStatus(`Sync failed: ${e.message}`));
            }
            this.setStatus(`${this.events.length} events stored. Last sync: ${new Date().toLocaleTimeString()}`);
            this.render();
        }

        // Single place to invoke the collector so forward + back-fill logic
        // always sees the current viewing range, and the progress bar is
        // driven consistently. Re-reads events + members after every sync.
        async _runSync() {
            const { from } = rangeBounds(this.settings);
            const startedAt = Date.now();
            this._showProgress({ label: "Starting sync…", indeterminate: true });
            const r = await this.collector.syncOnce({
                rangeFromTs: from,
                onProgress: (p) => this._updateProgress(p, startedAt),
            });
            this._hideProgress();
            if (r && !r.skipped) {
                this.events = await this.db.getAll("events");
                await this.members.upsertFromEvents(this.events);
                const secs = Math.round((Date.now() - startedAt) / 1000);
                this.setStatus(`Sync done in ${secs}s. Fetched ${r.fetched}, stored ${r.stored}, unparsed ${r.unparsed}. ${this.events.length} events total.`);
            }
            return r;
        }

        _showProgress({ label, pct, indeterminate }) {
            const root = this._el.querySelector("#fat-progress");
            const bar = this._el.querySelector("#fat-bar");
            const fill = this._el.querySelector("#fat-bar-fill");
            const text = this._el.querySelector("#fat-progress-text");
            root.classList.add("fat-visible");
            bar.classList.toggle("fat-indeterminate", !!indeterminate);
            if (!indeterminate && typeof pct === "number") {
                fill.style.width = Math.max(0, Math.min(100, pct)) + "%";
            }
            if (label) text.innerHTML = label;
        }

        _hideProgress() {
            const root = this._el.querySelector("#fat-progress");
            if (root) root.classList.remove("fat-visible");
        }

        // Translate a collector onProgress event into bar + ETA.
        // For back-fill we know fromTs..toTs so we can compute a real %:
        //   covered = toTs - oldestSeen   (seconds walked back)
        //   total   = toTs - fromTs
        //   pct     = covered / total
        // ETA = (elapsed / pct) - elapsed, updated each page so it sharpens
        // as the event density becomes known. Forward passes stay
        // indeterminate — they're usually small and completion is governed
        // by the "empty page" signal rather than a measurable distance.
        _updateProgress(p, startedAt) {
            const elapsedMs = Date.now() - startedAt;
            const elapsedS = Math.round(elapsedMs / 1000);
            const catShort = p.cat === "armoryDeposit" ? "deposits" : "actions";
            const passLabel = p.mode === "backfill" ? "back-fill" : "catch-up";

            let pct = null;
            let etaS = null;
            if (p.mode === "backfill" && p.toTs > p.fromTs) {
                const total = p.toTs - p.fromTs;
                const covered = Math.max(0, p.toTs - p.oldestSeen);
                pct = Math.min(100, Math.round((covered / total) * 100));
                if (pct > 1) {
                    const totalMs = elapsedMs / (pct / 100);
                    etaS = Math.max(0, Math.round((totalMs - elapsedMs) / 1000));
                }
            }

            const parts = [
                `<b>${catShort}</b> (${passLabel})`,
                `page <b>${p.pages}</b>`,
                `<b>${fmt.num(p.totals.stored)}</b> events stored`,
                `elapsed <b>${elapsedS}s</b>`,
            ];
            if (pct != null) parts.push(`progress <b>${pct}%</b>`);
            if (etaS != null) parts.push(`ETA <b>~${etaS}s</b>`);

            this._showProgress({
                label: parts.map((s) => `<span>${s}</span>`).join(""),
                pct,
                indeterminate: pct == null,
            });
        }

        render() {
            const body = this._el.querySelector("#fat-body");
            if (!this.api.key && this.activeTab !== "settings") {
                body.innerHTML = `<div class="fat-empty">
                    Set your Torn API key in the <b>Settings</b> tab to get started.
                    <br>Minimal access key with faction API permissions is enough.
                </div>`;
                return;
            }
            if (this.activeTab === "settings") return this.renderSettings(body);
            if (this.selectedMemberId) return this.renderDrilldown(body);
            if (this.activeTab === "members" || this.activeTab === "overview") return this.renderMembers(body);
        }

        renderControls() {
            const s = this.settings;
            const chips = CATEGORIES.map((c) => {
                const off = s.excludeCategories.includes(c);
                return `<span class="fat-chip ${off ? "fat-off" : ""}" data-cat="${c}">${CATEGORY_LABEL[c]}</span>`;
            }).join("");
            return `
            <div class="fat-controls">
                <label>Range:
                    <select id="fat-range">
                        <option value="week"${s.range==="week"?" selected":""}>Last 7 days</option>
                        <option value="month"${s.range==="month"?" selected":""}>Last 30 days</option>
                        <option value="all"${s.range==="all"?" selected":""}>All time</option>
                        <option value="custom"${s.range==="custom"?" selected":""}>Custom…</option>
                    </select>
                </label>
                <span id="fat-custom" style="display:${s.range==="custom"?"inline":"none"}">
                    <input type="date" id="fat-from">
                    →
                    <input type="date" id="fat-to">
                </span>
                <div style="flex:1"></div>
                <button class="fat-btn" id="fat-sync">Sync now</button>
            </div>
            <div style="margin-bottom:10px">${chips}</div>`;
        }

        wireControls(root) {
            // Any range change that widens the viewed window triggers a
            // back-fill so the user never sees a truncated report. Narrowing
            // the range is a pure view change — no sync needed.
            const maybeSyncOnRangeChange = () => this._syncIfRangeWidens();

            root.querySelector("#fat-range").addEventListener("change", (e) => {
                this.settings.range = e.target.value;
                this.saveSettings();
                this.render();
                maybeSyncOnRangeChange();
            });
            const from = root.querySelector("#fat-from");
            const to = root.querySelector("#fat-to");
            if (from) {
                if (this.settings.customFromTs) from.value = new Date(this.settings.customFromTs * 1000).toISOString().slice(0, 10);
                if (this.settings.customToTs) to.value = new Date(this.settings.customToTs * 1000).toISOString().slice(0, 10);
                from.addEventListener("change", () => {
                    this.settings.customFromTs = Math.floor(new Date(from.value).getTime() / 1000);
                    this.saveSettings();
                    this.render();
                    maybeSyncOnRangeChange();
                });
                to.addEventListener("change", () => {
                    this.settings.customToTs = Math.floor(new Date(to.value).getTime() / 1000) + 86399;
                    this.saveSettings();
                    this.render();
                });
            }
            root.querySelectorAll(".fat-chip").forEach((el) => {
                el.addEventListener("click", () => {
                    const cat = el.dataset.cat;
                    const arr = this.settings.excludeCategories;
                    const i = arr.indexOf(cat);
                    if (i >= 0) arr.splice(i, 1); else arr.push(cat);
                    this.saveSettings();
                    this.render();
                });
            });
            root.querySelector("#fat-sync").addEventListener("click", async () => {
                this.setStatus("Syncing…");
                try {
                    await this.members.syncCurrent();
                    await this._runSync();
                    this.render();
                } catch (e) {
                    this.setStatus(`Sync failed: ${e.message}`);
                }
            });
        }

        // Compare viewing range's lower bound to each category's committed
        // cursor.lowest. If any cursor is newer than the requested bound
        // (i.e. we haven't synced that far back), kick off a back-fill.
        _syncIfRangeWidens() {
            const { from } = rangeBounds(this.settings);
            if (from <= 0) {
                // "All time" range — always attempt a back-fill; the collector
                // no-ops when cursor.lowest is already 0.
                if (this._needsBackfill(0)) this._runSync().then(() => this.render());
                return;
            }
            if (this._needsBackfill(from)) this._runSync().then(() => this.render());
        }

        _needsBackfill(rangeFromTs) {
            const cursor = this.collector._readCursor();
            for (const cat of NEWS_CATEGORIES) {
                const cur = cursor[cat];
                if (!cur) return true; // never synced this category
                if (rangeFromTs < cur.lowest) return true;
            }
            return false;
        }

        renderMembers(body) {
            const membersMap = this.members._byId || new Map();
            const rows = Aggregator.rollup({
                events: this.events,
                members: membersMap,
                catalog: this.catalog,
                settings: this.settings,
            });
            const dir = this.sortDir === "asc" ? 1 : -1;
            rows.sort((a, b) => {
                const av = a[this.sortBy] ?? 0, bv = b[this.sortBy] ?? 0;
                if (typeof av === "string") return av.localeCompare(bv) * dir;
                return (av - bv) * dir;
            });

            const totals = rows.reduce((t, r) => {
                t.dep += r.deposited; t.con += r.consumed; return t;
            }, { dep: 0, con: 0 });

            const tableRows = rows.map((r) => {
                const netCls = r.net >= 0 ? "fat-pos" : "fat-neg";
                const leftCls = r.inFaction ? "" : "fat-left";
                return `<tr class="fat-row ${leftCls}" data-member="${r.id}">
                    <td>${escapeHtml(r.name)}</td>
                    <td>${fmt.money(r.deposited)}</td>
                    <td>${fmt.money(r.consumed)}</td>
                    <td class="${netCls}">${fmt.money(r.net)}</td>
                    <td>${r.depositCount}</td>
                    <td>${r.consumeCount}</td>
                </tr>`;
            }).join("");

            body.innerHTML = `
                ${this.renderControls()}
                <div style="margin-bottom:8px;color:#aaa">
                    <b>${rows.length}</b> members in range ·
                    deposited <span class="fat-pos">${fmt.money(totals.dep)}</span> ·
                    consumed <span class="fat-neg">${fmt.money(totals.con)}</span> ·
                    net <b>${fmt.money(totals.dep - totals.con)}</b>
                </div>
                <table>
                    <thead><tr>
                        <th data-sort="name">Member</th>
                        <th data-sort="deposited">Deposited</th>
                        <th data-sort="consumed">Consumed</th>
                        <th data-sort="net">Net</th>
                        <th data-sort="depositCount">#Dep</th>
                        <th data-sort="consumeCount">#Con</th>
                    </tr></thead>
                    <tbody>${tableRows || `<tr><td colspan="6" class="fat-empty">No events in selected range. Try widening the date range or click "Sync now".</td></tr>`}</tbody>
                </table>
            `;
            this.wireControls(body);
            body.querySelectorAll("th[data-sort]").forEach((th) => {
                th.addEventListener("click", () => {
                    const k = th.dataset.sort;
                    if (this.sortBy === k) this.sortDir = this.sortDir === "asc" ? "desc" : "asc";
                    else { this.sortBy = k; this.sortDir = "desc"; }
                    this.render();
                });
            });
            body.querySelectorAll("tr.fat-row").forEach((tr) => {
                tr.addEventListener("click", () => {
                    this.selectedMemberId = tr.dataset.member;
                    this.render();
                });
            });
        }

        renderDrilldown(body) {
            const membersMap = this.members._byId || new Map();
            const rows = Aggregator.rollup({
                events: this.events,
                members: membersMap,
                catalog: this.catalog,
                settings: this.settings,
            });
            const row = rows.find((r) => r.id === this.selectedMemberId);
            if (!row) {
                body.innerHTML = `<button class="fat-backbtn">← Back</button>
                    <div class="fat-empty">No data for this member in range.</div>`;
                body.querySelector(".fat-backbtn").addEventListener("click", () => {
                    this.selectedMemberId = null; this.render();
                });
                return;
            }

            const catSections = CATEGORIES.filter((c) => row.byCategory[c]).map((c) => {
                const b = row.byCategory[c];
                const items = Object.values(b.items).sort((a, b) => (b.dep$ + b.con$) - (a.dep$ + a.con$));
                const itemRows = items.map((it) => `
                    <tr>
                        <td>${escapeHtml(it.name)}</td>
                        <td>${fmt.num(it.depQty)}</td>
                        <td>${fmt.money(it.dep$)}</td>
                        <td>${fmt.num(it.conQty)}</td>
                        <td>${fmt.money(it.con$)}</td>
                    </tr>
                `).join("");
                return `<div class="fat-drilldown">
                    <h3>${CATEGORY_LABEL[c]} — deposited ${fmt.money(b.dep)}, consumed ${fmt.money(b.con)}</h3>
                    <table>
                        <thead><tr><th>Item</th><th>Deposited (qty)</th><th>Deposited ($)</th><th>Consumed (qty)</th><th>Consumed ($)</th></tr></thead>
                        <tbody>${itemRows}</tbody>
                    </table>
                </div>`;
            }).join("") || `<div class="fat-empty">No categorised activity in range.</div>`;

            body.innerHTML = `
                <button class="fat-backbtn">← Back to members</button>
                <h3 style="margin-top:0">${escapeHtml(row.name)} ${row.inFaction ? "" : "<span style='color:#c66;font-size:11px'>(left)</span>"}</h3>
                <div style="margin-bottom:12px;color:#aaa">
                    Deposited <span class="fat-pos">${fmt.money(row.deposited)}</span> ·
                    Consumed <span class="fat-neg">${fmt.money(row.consumed)}</span> ·
                    Net <b>${fmt.money(row.net)}</b>
                </div>
                ${catSections}
            `;
            body.querySelector(".fat-backbtn").addEventListener("click", () => {
                this.selectedMemberId = null; this.render();
            });
        }

        renderSettings(body) {
            const s = this.settings;
            body.innerHTML = `
                <div class="fat-kv">
                    <label for="fat-key">Torn API key</label>
                    <div>
                        <input type="text" id="fat-key" value="${escapeHtml(this.api.key || "")}" style="width:240px" autocomplete="off" spellcheck="false">
                        <button class="fat-btn fat-primary" id="fat-save-key">Save</button>
                        <div style="color:#888;font-size:11px;margin-top:4px">
                            Minimal key with faction API permission is enough. Reused from Supply Pack Analyzer if present.
                        </div>
                    </div>
                    <label>Took = consumed?</label>
                    <div>
                        <label><input type="checkbox" id="fat-took"${s.countTookAsConsumed?" checked":""}>
                            Count "took from armoury" as consumption</label>
                        <div style="color:#888;font-size:11px">Off by default — items a member takes to personal stash may still be used on faction business.</div>
                    </div>
                    <label>Storage</label>
                    <div>
                        <button class="fat-btn" id="fat-clear">Clear stored events and cursors</button>
                        <div style="color:#888;font-size:11px;margin-top:4px">Next sync will back-fill from the beginning.</div>
                    </div>
                    <label>Version</label>
                    <div>${VERSION}</div>
                </div>
            `;
            body.querySelector("#fat-save-key").addEventListener("click", () => {
                const v = body.querySelector("#fat-key").value.trim();
                try {
                    KeyResolver.saveKey(v);
                    this.api.setKey(v);
                    this.setStatus("API key saved.");
                    this.refresh();
                } catch (e) {
                    this.setStatus(e.message);
                }
            });
            body.querySelector("#fat-took").addEventListener("change", (e) => {
                s.countTookAsConsumed = e.target.checked;
                this.saveSettings();
                this.render();
            });
            body.querySelector("#fat-clear").addEventListener("click", async () => {
                if (!confirm("Clear all stored armoury events and reset cursors?")) return;
                await this.db.clear("events");
                localStorage.removeItem(LS.cursor);
                localStorage.removeItem(LS.progress);
                this.events = [];
                this.setStatus("Event store cleared.");
                this.render();
            });
        }

        saveSettings() { localStorage.setItem(LS.settings, JSON.stringify(this.settings)); }
    }

    function escapeHtml(s) {
        return String(s ?? "").replace(/[&<>"']/g, (c) => ({
            "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"
        }[c]));
    }

    function loadSettings() {
        try {
            const raw = localStorage.getItem(LS.settings);
            if (!raw) return { ...DEFAULT_SETTINGS };
            return { ...DEFAULT_SETTINGS, ...JSON.parse(raw) };
        } catch { return { ...DEFAULT_SETTINGS }; }
    }

    // ════════════════════════════════════════════════════════════
    //  Shared footer menu (eugene-torn-scripts userscripts)
    //  — 1 script installed: its icon goes in the footer directly.
    //  — 2+ installed: a single 3-dots menu holds them all and
    //    expands a row above the footer on click.
    //  Idempotent and duplicated verbatim across scripts. The
    //  __eugFooterMenuLoaded guard ensures setup runs once per page.
    // ════════════════════════════════════════════════════════════

    (function setupEugFooterMenu() {
        const W = (typeof unsafeWindow !== "undefined") ? unsafeWindow : window;
        if (W.__eugFooterMenuLoaded) return;
        W.__eugFooterMenuLoaded = true;
        W.__eugeneScripts = W.__eugeneScripts || [];

        const ROW_ID = "eug-footer-row";

        function injectCSS() {
            if (document.getElementById("eug-footer-style")) return;
            const style = document.createElement("style");
            style.id = "eug-footer-style";
            style.textContent = `
[data-eug="menu"]{background:linear-gradient(to bottom,#444,#2a2a2a)!important}
[data-eug="menu"]:hover{background:linear-gradient(to bottom,#555,#333)!important}
#${ROW_ID}{display:none;position:fixed;padding:4px;
  background:rgba(20,20,20,0.96);border:1px solid #444;border-radius:6px;
  gap:4px;z-index:2147483647;white-space:nowrap;pointer-events:auto}
#${ROW_ID}.eug-open{display:flex;flex-direction:row}
`;
            document.head.appendChild(style);
        }

        function injectEntryCSS(entry) {
            if (!entry.color) return;
            const id = `eug-color-${entry.id}`;
            const existing = document.getElementById(id);
            const dark = entry.colorDark || "#222";
            const hover = entry.hoverColor || entry.color;
            const css = `
[data-eug-id="${entry.id}"]{background:linear-gradient(to bottom, ${entry.color}, ${dark})!important}
[data-eug-id="${entry.id}"]:hover{background:linear-gradient(to bottom, ${hover}, ${entry.color})!important}
`;
            if (existing) { existing.textContent = css; return; }
            const el = document.createElement("style");
            el.id = id;
            el.textContent = css;
            document.head.appendChild(el);
        }

        function findRefBtn() {
            return document.getElementById("notes_panel_button")
                || document.getElementById("people_panel_button");
        }

        function getRow() { return document.getElementById(ROW_ID); }
        function closeRow() { const r = getRow(); if (r) r.classList.remove("eug-open"); }

        function openRow(menuBtn) {
            const row = getRow();
            if (!row) return;
            const rect = menuBtn.getBoundingClientRect();
            row.classList.add("eug-open");
            const rowRect = row.getBoundingClientRect();
            const gap = 6;
            const centerX = rect.left + rect.width / 2;
            let left = centerX - rowRect.width / 2;
            const maxLeft = window.innerWidth - rowRect.width - 4;
            left = Math.max(4, Math.min(left, maxLeft));
            row.style.left = left + "px";
            row.style.bottom = (window.innerHeight - rect.top + gap) + "px";
        }

        function makeScriptBtn(entry, refBtn, role) {
            const iconClasses = refBtn.querySelector("svg")?.className?.baseVal || "";
            const btn = document.createElement("button");
            btn.type = "button";
            btn.className = refBtn.className;
            btn.title = entry.name;
            btn.setAttribute("data-eug", role);
            btn.setAttribute("data-eug-id", entry.id);
            const svg = (entry.iconSVG || "").replace(/<svg\b([^>]*)>/, (match, attrs) =>
                /\sclass\s*=/.test(attrs) ? match : `<svg${attrs} class="${iconClasses}">`);
            btn.innerHTML = svg;
            btn.addEventListener("click", (e) => {
                e.preventDefault();
                e.stopPropagation();
                closeRow();
                try { entry.onClick(); } catch { /* noop */ }
            });
            injectEntryCSS(entry);
            return btn;
        }

        function makeMenuBtn(refBtn) {
            const iconClasses = refBtn.querySelector("svg")?.className?.baseVal || "";
            const btn = document.createElement("button");
            btn.type = "button";
            btn.className = refBtn.className;
            btn.title = "My userscripts";
            btn.setAttribute("data-eug", "menu");
            btn.innerHTML = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24" width="24" height="24" class="${iconClasses}">
                <defs><linearGradient id="eug_menu_grad" x1="0.5" x2="0.5" y2="1" gradientUnits="objectBoundingBox">
                    <stop offset="0" stop-color="#ddd"/><stop offset="1" stop-color="#999"/>
                </linearGradient></defs>
                <g fill="url(#eug_menu_grad)">
                    <circle cx="5" cy="12" r="2"/>
                    <circle cx="12" cy="12" r="2"/>
                    <circle cx="19" cy="12" r="2"/>
                </g>
            </svg>`;
            btn.addEventListener("click", (e) => {
                e.preventDefault();
                e.stopPropagation();
                const row = getRow();
                if (row && row.classList.contains("eug-open")) closeRow();
                else openRow(btn);
            });
            return btn;
        }

        const LEGACY_BUTTON_IDS = ["tat-footer-btn", "spa-footer-btn"];

        function render() {
            const refBtn = findRefBtn();
            if (!refBtn) return false;
            injectCSS();

            const parent = refBtn.parentNode;
            parent.querySelectorAll('[data-eug]').forEach((el) => el.remove());
            LEGACY_BUTTON_IDS.forEach((id) => {
                const el = document.getElementById(id);
                if (el) el.remove();
            });
            const oldRow = getRow();
            if (oldRow) oldRow.remove();

            const scripts = W.__eugeneScripts || [];
            if (scripts.length === 0) return true;

            if (scripts.length === 1) {
                parent.insertBefore(makeScriptBtn(scripts[0], refBtn, "solo"), refBtn);
            } else {
                const menuBtn = makeMenuBtn(refBtn);
                parent.insertBefore(menuBtn, refBtn);
                const row = document.createElement("div");
                row.id = ROW_ID;
                row.setAttribute("data-eug-row", "");
                for (const s of scripts) row.appendChild(makeScriptBtn(s, refBtn, "item"));
                document.body.appendChild(row);
            }
            return true;
        }

        function mount() {
            render();
            let pending = false;
            const obs = new MutationObserver(() => {
                if (pending) return;
                pending = true;
                requestAnimationFrame(() => {
                    pending = false;
                    const refBtn = findRefBtn();
                    if (refBtn && !refBtn.parentNode.querySelector('[data-eug]')) render();
                });
            });
            obs.observe(document.body, { childList: true, subtree: true });
        }

        W.addEventListener("eugene-scripts-updated", render);
        document.addEventListener("click", (e) => {
            const row = getRow();
            if (!row || !row.classList.contains("eug-open")) return;
            const menuBtn = document.querySelector('[data-eug="menu"]');
            if (menuBtn && menuBtn.contains(e.target)) return;
            if (row.contains(e.target)) return;
            closeRow();
        });
        document.addEventListener("keydown", (e) => { if (e.key === "Escape") closeRow(); });
        W.addEventListener("scroll", closeRow, { passive: true });
        W.addEventListener("resize", closeRow);

        W.registerEugeneScript = function (entry) {
            const list = W.__eugeneScripts;
            const i = list.findIndex((s) => s.id === entry.id);
            if (i >= 0) list[i] = entry;
            else list.push(entry);
            W.dispatchEvent(new CustomEvent("eugene-scripts-updated"));
        };
        W.mountEugeneFooterMenu = mount;
    })();

    // ════════════════════════════════════════════════════════════
    //  MAIN
    // ════════════════════════════════════════════════════════════

    const FAT_ICON_SVG = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24" width="24" height="24">
        <defs><linearGradient id="fat_icon_grad" x1="0.5" x2="0.5" y2="1" gradientUnits="objectBoundingBox">
            <stop offset="0" stop-color="#ddd"/><stop offset="1" stop-color="#999"/>
        </linearGradient></defs>
        <g fill="url(#fat_icon_grad)">
            <path d="M12 1 3 5v6c0 5.5 3.8 10.7 9 12 5.2-1.3 9-6.5 9-12V5l-9-4Zm0 2.2 7 3.1V11c0 4.5-3.1 8.8-7 10-3.9-1.2-7-5.5-7-10V6.3l7-3.1Z"/>
            <path d="M8 9h8v2H8zm0 4h8v2H8z"/>
        </g>
    </svg>`;

    async function main() {
        const db = new Database();
        await db.open();

        const key = KeyResolver.resolveTornKey();
        const api = new TornAPI(key);
        const catalog = new Catalog(api, db);
        const members = new MemberRegistry(api, db);
        const collector = new Collector(api, db, catalog);
        const settings = loadSettings();

        const ui = new UI({ db, api, collector, members, catalog, settings });
        ui.inject();

        const W = (typeof unsafeWindow !== "undefined") ? unsafeWindow : window;
        W.registerEugeneScript({
            id: "fat",
            name: "Faction Armory Tracker",
            color: "#3d6fd6",
            colorDark: "#1f3d6b",
            hoverColor: "#4a84f0",
            iconSVG: FAT_ICON_SVG,
            onClick: () => ui.toggle(true),
        });
        W.mountEugeneFooterMenu();
    }

    if (document.readyState === "loading") {
        document.addEventListener("DOMContentLoaded", main);
    } else {
        main();
    }
})();
