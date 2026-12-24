# DER-12301 · Which separable readouts keep weight under mixing on Gaussian integers

Milestone 3 (L1 to L2), next to [DER-12300](der_12300_power_chart_selector.md). Opens OWE-10301.
Source: an external model run (ChatGPT GPT-6 Astra Pro, 2026-11-18), rewritten here and checked
in Lean; the source's own Lean was a statement sketch only.

- Lean: [`fm/lean/Math/Probability/MixingClassification.lean`](../../../lean4/WitnessedDifference/MixingClassification.lean), 43 theorems, core only, no imports, axioms within `propext` and `Quot.sound`.
- Receipt: [`lean_receipts/wdp_mixing_classification_verification.json`](evidence/lean_receipts/wdp_mixing_classification_verification.json).
- Rust: [`mixing_classification.rs`](../../../code/rust/math/information_theory/information/mixing_classification.rs); checks [`test_mixing_classification.rs`](../../../code/rust/checks/checks_g07/tests/test_mixing_classification.rs) and 8 statement mutations in [`test_mixing_classification_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_mixing_classification_mutations.rs).

## In plain words

DER-12300 fixed a small class (integer sectors, power charts) and found the equal-weight square.
Here the class is opened up: each sector is a Gaussian integer `m + n i`, and the readout is any
separable `R(a, b) = u(a) + v(b)` with nonnegative values, zero at zero. No shape is assumed.

Weight keeping under `(a, b) ↦ (a + b, a − b)` then gives exactly two families:

1. the zero readout, at any scale;
2. scale 2, with `u = v = A m² + D m n + C n²` and `A ≥ 0`, `C ≥ 0`, `D² ≤ 4AC`
   (with `D = 2B` this is the source's `B² ≤ AC`).

So mixing forces "quadratic", not "square of the modulus". `m² + 2n²` and `(m + n)²` both keep
weight. The square of the modulus `w|z|²` is the case `A = C`, `D = 0`, and that is exactly what
quarter-turn invariance `q(iz) = q(z)` adds. **Correction to the reading of Milestone 3:** "only
the equal-weight square survives mixing" holds on integer sectors inside the power-chart class
(DER-12300). On Gaussian-integer sectors it needs the quarter-turn term, recorded as OWE-10301.

## What is checked in Lean

| Step | Theorems |
|---|---|
| Four axial states force scale 2 and one sector function, which is even | `four_axis_scale_two`, `sectors_equal`, `sector_even`, `sectors_equal_any_scale` |
| Keeping at scale 2 is the parallelogram law | `keeping_gives_parallelogram`, `parallelogram_keeps`, `parallelogram_any_scale` |
| Parallelogram ⇒ quadratic form, by second differences | `second_difference_zero`, `second_difference_affine`, `parallelogram_quadratic` |
| Every quadratic form keeps weight | `quadratic_parallelogram`, `quadratic_keeps` |
| Nonnegative ⇔ `A, C ≥ 0`, `D² ≤ 4AC` (integer witness `(−D, 2A)`) | `nonneg_iff_psd`, `witness_value`, `complete_square` |
| The classification | `classification`, `zero_keeps`, `nonzero_forces_scale_two` |
| The square is not forced; quarter turn selects it | `anisotropic_keeps`, `anisotropic_not_norm`, `quarter_turn_iff`, `qf_norm` |
| No finite test list suffices | `no_finite_test_suffices` (one extra unit at an untested point) |
| Seventeen tests accept data with no global extension | `S17`, `s17_passes`, `s17_zero_extension_fails`, `s17_no_global_extension`, `s17_not_nonneg` |

The classification is stated constructively: the forward direction gives the form and the
disjunction "scale 2 or zero form" without deciding whether `u` vanishes everywhere.

## What is not claimed

- Values are integers. The source states the result for nonnegative rationals; that version is
  not mechanised. The Rust replay checks the rational form `m²/2 + 2mn/3 + n²` as its multiple by 6.
- The source's relaxations (signed values, real values, the `c = √2` linear family, dropping
  zero normalisation) are not checked here.
- The countable sufficient test set `S∞` is not stated in Lean; the proof of `parallelogram_quadratic`
  uses exactly its two recurrences.

## Why it matters

**Physics.** The L2 step has one more term than the plan said. Mixing makes the readout a
quadratic form; it takes the quarter turn, the C4 phase that IMG-03 names, to make it the
modulus squared. That puts the phase symmetry, not the mixing, in charge of isotropy.

**Reasoning engine.** A check of a summary against finitely many mixed states can never certify
weight keeping (`no_finite_test_suffices`), and seventeen passing tests can still accept data no
global readout extends. An engine that certifies a readout from samples has to say which
infinite family it relies on, or say that it is sampling.

## Open

- **OWE-10301**: where quarter-turn invariance comes from.
- Continued in [DER-12303](der_12303_sign_matrix_mixing.md) for more sectors.
