# DER-9142 · Rational list normalization with a nonzero total

Given a finite list of weights in the existing constructed rational field, define the total by addition. Dividing each weight by a common denominator commutes with this sum. Choosing the list total as denominator gives sum one if that total is nonzero.

`divided_total` follows by list induction with `Q.zero_div` and `Q.add_div`. `normalize_total` composes this identity with `Q.div_self`. The all-unit two-entry fixture gives one half at each entry and total one. `integer_quotients_fail` checks the legacy integer counterexample. The rational theorem prices a supplied list and rational field. A probability interpretation also requires nonnegative inputs. The result makes no claim about how to select the weights.

The Rust test `normalised_multiplicities` checks reduced rational pairs returned by `normalized_multiplicity` and sums their numerators at a common denominator on finite count vectors. The function refuses a zero total, a total outside `u64`, and an invalid index. The two-entry case distinguishes this arithmetic from replacing the rational entries by integer quotients.

```powershell
lake build +WitnessedDifference.MultiplicityNormalization:olean
lake env lean fm/lean/Math/WitnessedDifference/MultiplicityNormalization.lean
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --lib normalised_multiplicities
```

[DAG](../../derivation_dag.json) · [Atlas claim](../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-9142) · [Legacy proof scope](../06_wdp/tfq_0552_wdp_finite_valuations.md) · [Lean](../../../fm/lean/Math/WitnessedDifference/MultiplicityNormalization.lean) · [Lean receipt](evidence/lean_receipts/rational_multiplicity_normalization_verification.json) · [Rust check and implementation](../../../code/rust/math/information_theory/information/local_observation.rs).
