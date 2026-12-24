# DER-12303 · More sectors: Hadamard mixing keeps the same forms, the cyclic sum map I + S keeps nothing

Milestone 3 (L1 to L2), the N-sector follow-up to [DER-12301](der_12301_mixing_classification.md).
Opens OWE-10303. Source: a further external model run (ChatGPT GPT-6 Astra Pro, 2026-11-18)
whose Lean was axioms only; rewritten here.

- Lean: [`fm/lean/Math/WitnessedDifference/SignMatrixMixing.lean`](../../../fm/lean/Math/WitnessedDifference/SignMatrixMixing.lean), 10 theorems, core only, imports `WitnessedDifference.MixingClassification`, axioms within `propext` and `Quot.sound`.
- Receipt: [`lean_receipts/wdp_sign_matrix_mixing_verification.json`](evidence/lean_receipts/wdp_sign_matrix_mixing_verification.json).
- Rust: [`mixing_classification.rs`](../../../code/rust/math/information_theory/information/mixing_classification.rs); checks in [`test_mixing_classification.rs`](../../../code/rust/checks/checks_g07/tests/test_mixing_classification.rs) (module `sign_matrices`) and 6 statement mutations in [`test_sign_matrix_mixing_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_sign_matrix_mixing_mutations.rs).

## In plain words

The source states: for a square ±1 matrix `T` of order `N ≥ 2`, a nonzero separable nonnegative
readout kept by `T` exists iff `Tᵀ T = N I`; then the scale is `N` and every sector carries the
same PSD form. So Hadamard matrices `H₄`, `H₈` keep the whole family of DER-12301, and adding
sectors does not force the modulus squared either. The cyclic sum map `I + S`,
`a_j ↦ a_j + a_{j+1}`, keeps no nonzero nonnegative, zero-normalised, separable readout. (The
cyclic shift `S` itself is a permutation, `SᵀS = I`, and keeps a common sector sum at scale 1.) Outside sign matrices, `T = [[1, 2], [1, −1]]` keeps `q(a) + 2q(b)` at
scale 3: unequal weights are possible when the matrix is not orthogonal.

## What is checked

| Claim | Lean | Rust (exact, finite) |
|---|---|---|
| `H₄` keeps every common quadratic form at scale 4, also `m² + 2n²` | `h4_keeps`, `h4_anisotropic_keeps` | 486 checks on `{0,1,i}^4`, six forms |
| `H₈` does the same at scale 8 | not in Lean | 39,366 checks on `{0,1,i}^8` |
| A nonzero readout kept by `H₄` has scale 4 | `h4_scale_four` | |
| Sign matrices of order 4: orthogonal iff the common `|z|²` keeps weight on `e_j + e_l` | not in Lean | 768 of 65,536, the same 768 |
| `I + S`, N = 3, 4: only the zero readout (nonnegative, zero-normalised, separable) | `cyclic3_only_zero`, `cyclic4_only_zero` | sampled values, six scales: only zero passes |
| `Tᵀ D T = 3D` example | `weighted_keeps` | exact matrix product |
| Perturbation at `z* = 5`: 26 → 101, defect −3 | `h4_perturbation_witness` | all 81 tests pass, witness fails |

## What is not claimed

The general sign-matrix theorem, the odd-part elimination that makes the `H₄` sectors equal,
and `H₈` in Lean are owed (OWE-10303). The quadratic criterion for arbitrary integer matrices
(`Σ_i t_ij t_il Q_i = c Q_j δ_jl`) is not checked.

## Why it matters

**Physics.** Orthogonality of the mixing is what keeps a quadratic readout; the cyclic sum map
`I + S`, which is not orthogonal, keeps no nonzero nonnegative, zero-normalised, separable
readout. That is the finite form of "unitary mixing keeps L2".

**Reasoning engine.** A test an engine can run, with its terms kept: if a proposed
re-presentation of evidence is a ±1 matrix that is not orthogonal, no nonzero *nonnegative,
zero-normalised, separable* summary survives it, for the cases checked here (`I + S` at
N = 3, 4; the claim for all N is owed, OWE-10303). A *signed* additive summary can survive: for
`T = [[1, 1], [1, 1]]` and `R(a, b) = Re a + Re b`, `R(T(a, b)) = 2 R(a, b)` (Rust only).

## Open

- **OWE-10303**: the sign-matrix theorem for all N in core Lean.
