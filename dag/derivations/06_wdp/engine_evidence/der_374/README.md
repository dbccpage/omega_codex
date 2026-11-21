# DER-374 · Single-segment journal recovery separates an unacknowledged tail

With a pin at a nonempty position in the current segment, recovery returns a partial result exactly when there is one extra record and its verified predecessor is the pinned head. An absent pin yields unverifiable.

Separate a recoverable append from a completed or unverifiable run. [Pinned Anomalon source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_replay/src/record_log.rs)

Lean checks `recovery_partial_iff`, `no_pin_unverifiable`. The finite Rust test is `recovery_requires_the_exact_one_record_tail`. [Assumptions and limits](../README.md) · [Lean receipt](../evidence/lean_receipts/engine_evidence.json) · [Rust receipt](../evidence/rust_verification.json)
