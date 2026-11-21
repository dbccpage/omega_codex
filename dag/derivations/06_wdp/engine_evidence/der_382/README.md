# DER-382 · Pooling preserves a shared false-discovery bound

If two count panels meet the same upper bound by exact cross multiplication, the summed panel meets it too. With a positive threshold denominator and nonempty panels, this is a bound on the pooled false-discovery proportion.

Combine compatible telemetry without averaging proportions or rounding across a threshold. [Pinned Anomalon source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_epistemic_immune_system/src/regulation.rs)

Lean checks `pooling_preserves_discovery_bound`. The finite Rust test is `pooling_preserves_a_common_exact_discovery_bound`. [Assumptions and limits](../README.md) · [Lean receipt](../evidence/lean_receipts/engine_evidence.json) · [Rust receipt](../evidence/rust_verification.json)
