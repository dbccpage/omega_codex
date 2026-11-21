# DER-381 · False-positive rates require true-negative counts

For a fixed positive false-positive count, distinct true-negative counts give unequal false-positive rates by exact cross multiplication. Fixing the reported true-positive and false-positive totals therefore leaves the false-positive rate undetermined without true-negative information.

State exactly which rate the current telemetry can support. [Pinned Anomalon source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_epistemic_immune_system/src/regulation.rs)

Lean checks `missing_negatives_change_fpr`. The finite Rust test is `positive_false_count_cannot_fix_fpr_without_true_negatives`. [Assumptions and limits](../README.md) · [Lean receipt](../evidence/lean_receipts/engine_evidence.json) · [Rust receipt](../evidence/rust_verification.json)
