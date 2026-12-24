# DER-9707: incremental F2 repair

Receipt of `WitnessedDifference.IncrementalF2Repair`
([Lean](../../../../fm/lean/Math/WitnessedDifference/IncrementalF2Repair.lean)), the formal basis of
HYP-B2: F2 syndrome and dual-basis maintenance under cochain updates, static cocycle
invalidation under an edge-incidence toggle, and rank-one row-update repair. It imports
DER-254. The receipt censuses the 47 public theorems; 19 private lemmas are not censused.
Rust: `checks_g04/tests/test_bench_incremental_repair.rs` and the gated mutations in
`checks_g09/tests/test_wave1_wave2_mutations.rs`.
