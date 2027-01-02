# SG0 Walk Ideas — Omega Engine OS (`ANA-001-OEOS`)

**AuthorityEffect:** `None` (`certified_implies_authorized: false`)  
**Source:** Deduplicated extraction from retired `experiments/sg0/walks/` files (`plan_and_results.md`, `live-{ledger,replay,run}.jsonl`, `run_two_ships_walk.py`, `regge_walk_expedition_i/ii`, `two_rules_walks_i`). Normalized Two Rules trace rows live in [`atlas/ANA-002-MOSCOW/.codex/trace/historical/sg0_walks_trace.jsonl`](../../ANA-002-MOSCOW/.codex/trace/historical/sg0_walks_trace.jsonl).

## Retained Operating Ideas

1. **Pre-dispatch conservative cost gate (`run_two_ships_walk.py`, scaffold — not run):** Compute `bound = (len(prompt) + MAX_TOKENS) * PRICE_PER_TOKEN_UPPER` and refuse dispatch before any network call when `spent + bound > BUDGET_USD` (default `0.0`).
2. **Missing cost is unknown, never zero (`TR-020`, `live-run.jsonl`):** Across 20 dispatches, 19 reported cost (`$0.0325416054` known across 19 calls) while `TR-020` had `cost_usd: null`. Dashboards and budget ledgers must treat missing cost as unavailable rather than `0`.
3. **Retain raw provider response before settlement (`plan_and_results.md`):** The SG0 adapter kept visible text, aggregate tokens, and reported cost, but dropped original HTTP responses, generation IDs, served-model identifiers, finish reasons, reasoning-token splits, and latency. Future runtime adapters should persist raw response bytes before deriving settlements.
4. **Action / Guard / Preservation separation (`TR-015`, `TR-018` — finite host-checked):** Keep object-level actions (`R1` repair / `R2` construct), guard decision status (`witnessed obstruction` / `exhaustive absence` / `unresolved`), and preservation contracts (fixed carrier, demand, coverage, and acceptance terms) as distinct runtime fields.
5. **Subordinate model steering & closing audit gate (`run_two_ships_walk.py`):** Treat model-proposed `next_prompt` text strictly as subordinate to the host's scheduled task, and refuse closing verdicts (`TS-030`) unless declared prerequisite audit records (`TS-026`, `TS-028`) exist, parsed, and contain `claims`.

