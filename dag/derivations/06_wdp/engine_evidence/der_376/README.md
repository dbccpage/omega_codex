# DER-376 · Pending charges and settlement without overrun

A pending reservation continues to consume its reserved amount. Replacing that charge with actual usage at most the reserved amount preserves a previously satisfied limit. An extra reservation that would exceed the pending total is inadmissible.

Keep unresolved usage charged through recovery and distinguish measured overruns. [Pinned Anomalon source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_woland/src/research_loop/budget.rs)

Lean checks `settlement_preserves_limit`, `pending_recovery_refuses_extra`. The finite Rust test is `pending_charge_survives_and_non_overrun_settlement_fits`. [Assumptions and limits](../README.md) · [Lean receipt](../evidence/lean_receipts/engine_evidence.json) · [Rust receipt](../evidence/rust_verification.json)
