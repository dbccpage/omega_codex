# DER-15010 · Squared-Link Gram / Cayley-Menger Normalization and Partial-Inverse `QuadExt D` Separation

Wave 1 Test 1b (`H_refinement` Gravity leg, `claim_version: v1`) derivation record paired with [`der_15011_rational_schlafli_stiffness.md`](der_15011_rational_schlafli_stiffness.md) and [`der_15012_curvature_refinement_lantern.md`](der_15012_curvature_refinement_lantern.md).

## 1. Record

- **Node:** `DER-15010` (`claim_version: v1`, all constants verified unchanged from the frozen specification)
- **Terms (`holds_on`):** `S0_lean_core_host` (`OWE-01`) only; zero new terms introduced
- **Lean 4.33.0 core module:** [`fm/lean/Math/Geometry/CayleyMengerSchlafli.lean`](../../../lean4/WitnessedDifference/CayleyMengerSchlafli.lean) (`WitnessedDifference.CayleyMengerSchlafli`, Sections 1–4; `123` exported theorems total across `DER-15010` and `DER-15011`, zero Mathlib, zero `sorry`/`admit`/`native_decide`/`Classical.choice`, Lean kernel dependencies strictly within `{propext, Quot.sound}`)
- **Executable exact Rust oracle:** [`code/rust/math/information_theory/information/cayley_menger_schlafli.rs`](../../../code/rust/math/information_theory/information/cayley_menger_schlafli.rs) (`BigInt`/`BigRational`, zero `f32`/`f64`, 100% checked arithmetic and bounds-checked slice indexing returning typed `GeoRefused`) and [`code/rust/checks/checks_g07/tests/test_cayley_menger_schlafli.rs`](../../../code/rust/checks/checks_g07/tests/test_cayley_menger_schlafli.rs) (`der_15010_quadext_gram_cayley_menger_and_refusals`)
- **Lean statement-mutation suite:** [`code/rust/checks/checks_g09/tests/test_cayley_menger_schlafli_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_cayley_menger_schlafli_mutations.rs) (`M01_cms_quadInv_split_zero_divisor_claims_nonzero_product`; 1 mutated source file rejected by the compiler under `OMEGA_TEST_LEAN_MUTATIONS=1`)
- **Read-only reference provenance:** `QuadExt D` quadratic-tower design ideas cross-checked against `theory_of_finite_quantum_mechanics@89389282188f427b2e5fb7ffa49d867f7972074e` (`lean4/U1QuadraticTowerAndCayleyStone.lean`), reconstructed constructively in Lean 4.33.0 core over `WitnessedDifference.FiniteHermitianization.Q` with explicit norm-checked partial inversion and mixed-radical non-containment theorems; `code/rust/checks/checks_g07/bin/check_cayley_menger_volume.rs` inspected for Gauss vs Leibniz cross-checked determinant discipline.
- **Units:** Squared link lengths `s_{ij} in Q` and Gram/Cayley-Menger determinants (all angle quantities in `CayleyMengerSchlafli.lean` use radian units, strictly separated from the full-turn units of `CurvatureRefinement.lean`).
- **Layer:** Formal algebraic identity and structural obstruction over `Q` (`S0_lean_core_host`); not a continuum Riemannian manifold construction or empirical measurement.

## 2. Task, Comparison Class, and Cost Measure

- **Task:** Express simplex metric determinants purely in rational squared link lengths `s_{ij}`, establish the exact determinant identity between the bordered Cayley-Menger matrix and the vertex-0 Gram matrix in dimensions `d = 2, 3, 4` (and general `d`), equip the single-radicand quadratic ring `QuadExt D` with norm-checked partial inversion that refuses split zero divisors, and test whether a single `QuadExt D` suffices to host all linear metric invariants of a single 3-simplex.
- **Comparison class:** Symmetric zero-diagonal rational squared-link tables `SqTable d` on `d + 1` vertices (`d = 2, 3, 4` and general `d : Nat`), single-radicand quadratic extension rings `QuadExt D := Q x Q` parameterized by `D : Int`, and concrete 3-simplex fixtures `(0, e_1, e_2, e_3)` and the unit regular tetrahedron.
- **Cost measure:** Exact rational ring operations over `Q` (`BigRational` in Rust), exact multiplicative norm `qnorm (a, b) = a^2 - D b^2`, and typed `GeoRefused` refusal on zero-norm inversion, non-positive leading Gram minors, singular matrices, or invalid tables.

## 3. Checked Results (`WitnessedDifference.CayleyMengerSchlafli`)

1. **Constructive irrationality base (`not_nat_sq_eq_two_mul_sq`, `not_nat_sq_eq_three_mul_sq`, `not_nat_sq_eq_six_mul_sq`, `not_rat_sq_eq_two`, `not_rat_sq_eq_three`, `not_rat_sq_eq_six`):** Constructive strong-induction descent over `Nat` and `Q` shows no rational number squares to `2`, `3`, or `6`.
2. **Partial-inverse `QuadExt D` and `D = 1` split zero-divisor refusal (`QuadExt.qnorm_mul`, `QuadExt.quadInv_error_iff`, `QuadExt.quadInv_mul_cancel`, `QuadExt.quadInv_split_zero_divisor_refused`):**
   - `QuadExt D` forms a commutative ring with multiplicative norm `qnorm (x * y) = qnorm x * qnorm y`.
   - Partial inversion `quadInv : QuadExt D -> Except GeoRefused (QuadExt D)` returns `Except.ok ⟨x.re / n, -x.im / n⟩` with two-sided inverse cancellation when `n = qnorm x != 0`, and returns `Except.error (GeoRefused.zeroNorm D x.re x.im)` iff `qnorm x = 0`.
   - At `D = 1`, `u = (1, 1)` and `v = (1, -1)` are both nonzero, satisfy `u * v = 0`, and `quadInv u = Except.error (GeoRefused.zeroNorm 1 1 1)`.
3. **Mixed-radical non-containment (`QuadExt.no_single_quadExt_contains_sqrt2_and_sqrt3`, `cornerTet_gram_cm_and_mixed_radicals`, `regularUnitTet_gram_cm_and_mixed_radicals`):**
   - For every `D : Int`, `QuadExt D` cannot simultaneously contain elements squaring to `2` and `3` (their scaled product would yield a rational square root of `6`).
   - On the corner tetrahedron `(0, e_1, e_2, e_3)`, diagonal link `(1, 2)` has squared length `2` (requiring `sqrt(2)`) while opposite face `(1, 2, 3)` has `16 A^2 = 12` (requiring `sqrt(3)`), and on the unit regular tetrahedron (`s = 1`), face area `sqrt(3)/4` requires `sqrt(3)` while volume `sqrt(2)/12` (`det(G) = 1/2`) requires `sqrt(2)`. Hence no single `QuadExt D` hosts all linear lengths, face areas, and volumes of even one elementary rational tetrahedron, motivating the radical-free squared-link formulation in `DER-15011`.
4. **General Cayley-Menger / Gram determinant identity and Heron `16 A^2` (`det_mul`, `det_cmMat_eq`, `cayley_menger_d2`, `cayley_menger_d3`, `cayley_menger_d4`, `heron_16_area_sq`, `regularUnit4Simplex_gram_cm`):**
   - Constructive row-reduction `det (matMul A B) = det A * det B` and `det (cmMat T) = (-1)^(d+1) 2^d det (gramMat T)` hold for all `d : Nat`, specialized to `-4 det(G)` (`d = 2`), `+8 det(G)` (`d = 3`), and `-16 det(G)` (`d = 4`).
   - For every triangle `T : SqTable 2`, `4 det(G) = 2ab + 2bc + 2ca - a^2 - b^2 - c^2 = -det(cmMat T)`.

## 4. Exact Rust Replay and Refusal Checks

In `test_cayley_menger_schlafli::der_15010_quadext_gram_cayley_menger_and_refusals`:
- Verified `QuadExt` norm multiplicativity, `D = 2` inverse cancellation, `D = 1` split zero-divisor refusal (`GeoRefused::ZeroNorm { radicand: 1 }`), and mismatched-radicand refusal.
- Verified `!(quad_ext_contains_sqrt(D, 2) && quad_ext_contains_sqrt(D, 3))` exhaustively across `D in -20..=20` alongside corner tetrahedron (`det(G) = 1`, `det(CM) = 8`, `16 A_{123}^2 = 12`) and unit regular tetrahedron (`det(G) = 1/2`, `det(CM) = 4`).
- Cross-checked Gauss elimination against Leibniz expansion (`det_checked`) for `det(CM) = (-1)^(d+1) 2^d det(G)` on asymmetric `d = 2, 3, 4` simplices and Heron `16 A^2 = 576` on the `(3, 4, 5)` right triangle.
- Verified typed `GeoRefused` returns on asymmetric tables, nonzero diagonals, degenerate collinear Gram minors (`NonPositiveGramMinor { dim: 2 }`), singular inversion (`SingularMatrix { dim: 2 }`), and negative square-root inputs (`NegativeSqrtInput`).

## 5. Claim Hygiene Summary

1. **What this artifact supports:** Exact rational Gram/Cayley-Menger determinant equivalence across all dimensions `d` (including `d = 2, 3, 4` and Heron `16 A^2`), norm-checked partial inversion on `QuadExt D` refusing `D = 1` split zero divisors, and the structural obstruction that no single `QuadExt D` contains both `sqrt(2)` and `sqrt(3)` (needed jointly on `(0, e_1, e_2, e_3)` and the unit regular tetrahedron).
2. **What it does not support:** Construction of an arbitrary real algebraic closure or analytic non-algebraic angle functions (`arccos`, `sin`, `cos`) inside `S0_lean_core_host`, or metric embeddability of arbitrary non-Euclidean squared-link tables without Sylvester positivity checks.
3. **Narrowest defensible claim:** Over `Q` under `S0_lean_core_host`, squared-link Gram and Cayley-Menger determinants satisfy `det(CM) = (-1)^(d+1) 2^d det(G)` without radicals, `QuadExt D` supports exact partial inversion with `D = 1` zero-divisor refusal, and single-radicand extensions `QuadExt D` cannot simultaneously host `sqrt(2)` and `sqrt(3)` on a single rational tetrahedron.
4. **Next test needed:** Use the radical-free rational Gram inverse `G^{-1}` and barycentric gradient matrix `B` to certify the rational Schlafli identity in `d = 3, 4` and the fixed-boundary stellar Regge Hessian (`DER-15011`).
