# Faction Armory Tracker

A [Torn City](https://www.torn.com) userscript for faction leaders that parses `/faction/news` and builds a **per-member deposit vs. consumption ledger** for the faction armoury — who's putting value in, who's taking it out, across any date range.

Works on desktop browsers (Tampermonkey / Violentmonkey) and inside **Torn PDA**.

---

## What it does

Every armoury action in Torn — a deposit, a use, a loan, a blood-bag refill, a pack open — is logged to the faction news feed. Faction Armory Tracker:

1. Pulls `/faction/news?cat=armoryDeposit` and `cat=armoryAction` incrementally (per-category cursor in local storage so reloads don't refetch).
2. Parses each news entry against the live text shapes (`deposited Nx <Item>`, `used one of the faction's <Item> items`, `loaned Nx <Item> to <target> from the faction armory`, `retrieved`, `returned`, `filled`, `opened`).
3. Resolves item name → id → market-price via the Torn items catalog, pinning the unit value at ingest time so later price drift doesn't re-value historical consumption.
4. Shows a **sortable member table** with columns for deposited $, consumed $, net, and activity counts.
5. Clicking a row opens a **per-category breakdown** (Weapons / Armor / Temporary / Medical / Consumables / Drugs / Boosters / Utilities / Loot / Points) with item-level quantities.

---

## Features

- **Date range presets**: last 7 days, last 30 days, all time, or custom from/to picker.
- **Category exclusion chips** — click to toggle any armoury tab out of the totals.
- **Ex-member attribution** — users that appear in news but are no longer on `/faction/members` are marked "left" and displayed in a muted color, so you can still see their historical contribution.
- **Range-aware back-fill** — widening the range (7d → 30d → all time) back-fills exactly the missing older window without re-fetching what's already stored. Narrowing is a pure view change with no API calls.
- **Rate-limit survival** — if Torn responds with error 5 (Too many requests), the whole sync queue pauses for 60 seconds (with a visible countdown) and resumes where it stopped. Per-page checkpointing means browser close / reload mid-sync doesn't lose progress either.
- **Live progress band** during sync: current category, pass (catch-up / back-fill), page count, events stored, elapsed seconds, and a real ETA for back-fill.

---

## Install

1. Install a userscript manager (Tampermonkey / Violentmonkey).
2. Open [`faction-armory-tracker.user.js`](./faction-armory-tracker.user.js) and paste its contents into a new script.
3. Open any `torn.com` page, click the shield icon in the footer, enter your Torn API key in Settings, and hit **Sync now**.

Minimal access key with faction API permissions is enough — the two armoury news categories don't require a Limited / Full key. The catalog endpoint also works with minimal.

---

## Limitations

- **Market price is current, not historical.** Torn's public API doesn't expose historical prices, so `unitValue` is pinned at ingest time and stays constant after that — it does not represent the price at the moment the event actually happened. New events use today's market price.
- **First sync on an active faction is slow.** 100 events per page × 750 ms pacing. A month of data is usually under a minute; "all time" on a very active faction can take several minutes (and may be paused for 60 s at a time by rate limiting). The progress bar with ETA makes the wait observable.
- **Organized-crime consumption** shows as individual member events if the OC tools attribute them per-user; otherwise OC use is credited to the faction-wide pool. Watch the per-member "Used" column around big OC executions to tell them apart.
- **Loans are $0** by default — the item is still faction property. If you want to treat "took to personal stash" as consumption, toggle it in Settings.

---

## Privacy

- All data stays in your browser (IndexedDB for events, localStorage for cursors / settings).
- The script talks only to `api.torn.com`.
- No backend, no telemetry.

---

## Like the script?

Send a Xanax to [eugene_s [4192025]](https://www.torn.com/profiles.php?XID=4192025).
