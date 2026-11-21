# DER-378 · Acknowledged requests replay the stored outcome

If the first matching key in an acknowledged prefix has outcome a, then appending any suffix preserves the stored-a decision for that key and the replay selects no execution.

Keep acknowledged effects from being executed again during replay. [Pinned Anomalon source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_replay/src/record_log.rs)

Lean checks `acknowledged_replay_stays_stored`. The finite Rust test is `acknowledged_replay_selects_stored_answer`. [Assumptions and limits](../README.md) · [Lean receipt](../evidence/lean_receipts/engine_evidence.json) · [Rust receipt](../evidence/rust_verification.json)
