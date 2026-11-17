# Guarded query and latency planning

Side branch for prefix-budget agreement, correction-window ticks, and planner, latency, and partition fixtures. The checked statements live in `CognitiveWarfare.GuardedQuery` with an empty import closure. The depth-2 query fixture stays at DER-152. The three-window obstruction stays at DER-52. Report-only acceptance stays at DER-153.

- DER-10556 records the prefix-budget agreement and the last admitted state.
- DER-10557 records the query gap and the correction-window ticks.
- DER-10558 records the planner receipt, the latency clip, and the partition fixtures.
- OWE-8029 keeps the process clock, named refusal enumerations, and the large searches unformalized.

No new axiom is declared. The Rust check is `code/rust/tests/cw_guarded_query.rs`.
