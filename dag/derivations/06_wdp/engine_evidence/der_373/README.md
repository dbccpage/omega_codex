# DER-373 · External journal pins reject shorter histories

Given a separately retained head pin, a journal whose record count is strictly shorter fails exact head verification even if the reported head token equals the pinned token.

Detect a valid but truncated history before presenting a run as complete. [Pinned Anomalon source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_replay/src/append_log.rs)

Lean checks `strict_prefix_refused`. The finite Rust test is `truncated_prefix_never_completes`. [Assumptions and limits](../README.md) · [Lean receipt](../evidence/lean_receipts/engine_evidence.json) · [Rust receipt](../evidence/rust_verification.json)
