# SG0 Walk Ideas — Symbol Game (`ANA-004-SYMBOLGAME`)

**AuthorityEffect:** `None` (`certified_implies_authorized: false`)  
**Source:** Deduplicated extraction from retired `experiments/sg0/walks/` files (`plan_and_results.md`, `live-{ledger,replay,run}.jsonl`, `regge_walk_expedition_i/ii`, `two_rules_walks_i`). Machine-readable Two Rules trace rows live in [`atlas/ANA-002-MOSCOW/.codex/trace/historical/sg0_walks_trace.jsonl`](../../ANA-002-MOSCOW/.codex/trace/historical/sg0_walks_trace.jsonl).

## Retained Protocol & Game Ideas

1. **Strict single-string `claim_kind` schema (`plan_and_results.md`):** Seven replies in the Two Rules walk returned arrays where a single string was expected, causing parse failures (`8/20` malformed). Keep claim classification strictly scalar and refuse malformed envelopes rather than coercing them.
2. **Valid JSON != valid proposal (`TR-020` — malformed):** A 22-character JSON response (`{"type":"json_object"}`) parsed as JSON while omitting every required proposal field. Shape validation must assert required domain fields, not just JSON syntax.
3. **Distinct outcome classes in replay records:** Never collapse `refused` (invalid carrier/payload, e.g., `TR-003` referencing point `2` on a two-point carrier), `checked false statement`, `checked countermodel` (`TR-001`, `TR-008`, `TR-014`, `TR-016`), and `unverified prose` (`malformed`).
4. **Missing witness != demonstrated absence (`TR-005`, `TR-008`, `TR-016`):** Finite partial observations (`TR-008` two-point, `TR-016` three-point host-checked) separate an unobserved obstruction from exhaustive observed absence. Wire formats must preserve an explicit `unresolved` / `unavailable` state.
5. **Same collision disappearance != same-task repair (`TR-017` — hold-only check):** Report refinement and demand weakening both remove a collision on a two-point table; the game contract must bind the original demand and carrier so weakening cannot masquerade as repair.

