# DER-379 · Child receipts require every bound parent

If a child lists a required parent key and digest, and current lookup for that key is missing or differs, then the child's parent binding check fails.

Invalidate downstream evidence when a parent receipt changes. [Pinned Anomalon source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_state/src/witness_receipt_dag.rs)

Lean checks `changed_parent_refuses`. The finite Rust test is `any_missing_or_changed_parent_invalidates_child`. [Assumptions and limits](../README.md) · [Lean receipt](../evidence/lean_receipts/engine_evidence.json) · [Rust receipt](../evidence/rust_verification.json)
