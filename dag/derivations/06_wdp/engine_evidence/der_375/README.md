# DER-375 · Accepted dispatch reservations preserve three resource limits

From a spend vector within its call, token and cost limits, every successful finite run of fresh reservations returns a vector within all three limits.

Keep provider admission within all three declared limits. [Pinned Anomalon source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_woland/src/research_loop/budget.rs)

Lean checks `reservations_preserve_limits`. The finite Rust test is `every_accepted_reservation_prefix_fits`. [Assumptions and limits](../README.md) · [Lean receipt](../evidence/lean_receipts/engine_evidence.json) · [Rust receipt](../evidence/rust_verification.json)
