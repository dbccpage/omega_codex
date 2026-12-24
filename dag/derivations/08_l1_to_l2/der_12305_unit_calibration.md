# DER-12305 · Where the unit of the square readout comes from

Milestone 3 (L1 to L2), after [DER-12304](der_12304_inner_separability.md). Opens OWE-10306 to
OWE-10309. Source: an external model run (ChatGPT GPT-6 Astra Pro, 2026-11-18); the Lean here is
new and replaces its axioms.

- Lean: [`fm/lean/Math/WitnessedDifference/UnitCalibration.lean`](../../../fm/lean/Math/WitnessedDifference/UnitCalibration.lean), 15 theorems, core only, imports `WitnessedDifference.InnerSeparability`, axioms within `propext` and `Quot.sound`.
- Receipt: [`lean_receipts/wdp_unit_calibration_verification.json`](evidence/lean_receipts/wdp_unit_calibration_verification.json).
- Rust: [`mixing_classification.rs`](../../../code/rust/math/information_theory/information/mixing_classification.rs); checks in [`test_mixing_classification.rs`](../../../code/rust/checks/checks_g07/tests/test_mixing_classification.rs) (module `unit_calibration`) and 6 statement mutations in [`test_unit_calibration_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_unit_calibration_mutations.rs).

## In plain words

DER-12304 left one number free: `q = w (m² + n²)` with `w = q(1,0)` (`unit_reading`). No law that
survives rescaling can fix it: if such a law holds for one positive `w`, it holds for all
(`homogeneous_cannot_fix`); inner separability and the mixing law are such laws
(`split_homogeneous`, `mix_homogeneous`). Fixing `w` takes a term that is not homogeneous.

| Term (all chosen, none forced) | What it fixes | Lean |
|---|---|---|
| coprime counting: natural values on all of `ℤ²`, no common divisor but units (OWE-10306) | `w = 1` | `coprime_count_iff` |
| atomic shared unit: one atom agrees with the mark count, `q(1,0) = L(1,0)` (OWE-10307) | `w = 1` | `atom_agreement_iff` |
| a stated total over a finite list, `w D = t`, `D ≠ 0` | at most one `w` | `calibration_unique`, `normalization_sum` |
| ratio-only observation (OWE-10308) | nothing: cross ratios hold for every `w` | `ratio_free` |

Ratio-only observation is not forced: the ratio to the mark count reads `w` itself
(`ratio_to_marks_reads_w`). Two parties with fixed readouts agree on every record exactly when
their weights are equal (`exchange_iff`), so exchange shares a unit but cannot supply one.

At `w = 1` the square and the mark count differ by `|m|(|m| − 1) + |n|(|n| − 1)`
(`square_minus_mark`), so they agree exactly on `{-1, 0, 1}²` (`square_eq_mark_on_unit_box`):
L1 and L2 read one atom the same way and part only on composite records.

Changing the counting lattice changes the coprime weight: `1` on `ℤ²`, `1/2` on `Mℤ²`, `2` on
`M⁻¹ℤ²` (Rust only). Reversing `M` on the same lattice does not.

## What is not claimed

- Integer weights in Lean; the rational weights `1/2`, `2` and the normalization `w = 1/D` are
  replayed in Rust only.
- That the count is a physical count, that `w` is a probability, or any tie to a physical unit or
  to `ħ` (OWE-10309, with OWE-10305).

## Why it matters

**Physics.** The scale of the Born-type readout is a convention fixed by a chosen count, not by
mixing or bookkeeping; with coprime counting it is 1 and matches the mark count on atoms.

**Reasoning engine.** A claim that some law "forces the normalization" can be checked by asking
whether the law survives rescaling; if it does, the claim is false.
