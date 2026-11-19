# DER-15011 · Radical-Free Rational Schlafli Identity (`d = 3, 4`), Stellar Regge Stiffness Hessian, and `OWE-10701` Part (a) Assessment

Wave 1 Test 1b (`H_refinement` Gravity leg, `claim_version: v1`) derivation record paired with [`der_15010_quadext_cayley_menger.md`](der_15010_quadext_cayley_menger.md) and [`der_15012_curvature_refinement_lantern.md`](der_15012_curvature_refinement_lantern.md).

## 1. Record

- **Node:** `DER-15011` (`claim_version: v1`, all constants verified unchanged from the frozen specification)
- **Terms (`holds_on`):** `S0_lean_core_host` (`OWE-01`) only; zero new terms introduced
- **Lean 4.33.0 core module:** [`lean4/WitnessedDifference/CayleyMengerSchlafli.lean`](../../../lean4/WitnessedDifference/CayleyMengerSchlafli.lean) (`WitnessedDifference.CayleyMengerSchlafli`, Sections 5–6; `123` exported theorems total across `DER-15010` and `DER-15011`, zero Mathlib, zero `sorry`/`admit`/`native_decide`/`Classical.choice`, Lean kernel dependencies strictly within `{propext, Quot.sound}`)
- **Executable exact Rust oracle:** [`code/rust/src/spine/information/cayley_menger_schlafli.rs`](../../../code/rust/src/spine/information/cayley_menger_schlafli.rs) (`evaluate_schlafli`, `audit_stellar_regge_hessian`) and [`code/rust/checks/checks_g07/tests/test_cayley_menger_schlafli.rs`](../../../code/rust/checks/checks_g07/tests/test_cayley_menger_schlafli.rs) (`der_15011_rational_schlafli_d3_d4_stellar_hessian_and_mutation1`)
- **Lean statement-mutation suite:** [`code/rust/checks/checks_g09/tests/test_cayley_menger_schlafli_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_cayley_menger_schlafli_mutations.rs) (`M02_cms_schlafli_upper_sum_claims_nonzero`, `M03_cms_stellar_hessian_claims_half_entry` killed under `OMEGA_TEST_LEAN_MUTATIONS=1`)
- **Read-only reference provenance:** `dag/derivations/03_finite_obstruction/gravity/der_12700_box_regge_action.md` (`OWE-10701`), `lean4/WitnessedDifference/FiniteGravityObstructions.lean` (`OWE-10701` part b), and `theory_of_finite_quantum_mechanics@89389282188f427b2e5fb7ffa49d867f7972074e` (`ReggeFiniteAction.lean`, `CochainCurvatureReggeDeficit.lean`), reconstructed purely in Lean 4.33.0 core over `Q`.
- **Units:** **Radian units** throughout `CayleyMengerSchlafli.lean` for Schlafli dihedral differentials and the stellar Regge Hessian `K = (1/4) 1 1^T`, kept strictly separated from the full-turn units of `CurvatureRefinement.lean`.
- **Layer:** Formal algebraic derivation and exact rational linearization over `Q` (`S0_lean_core_host`); not a continuum smooth manifold variational principle or analytic non-algebraic construction of `arccos`.

## 2. Task, Comparison Class, and Cost Measure

- **Task:** (1) Derive the radical-free rational Schlafli cancellation identity `sum_{0 <= i < j <= d} T_{ij} = 0` in pure `Q` for arbitrary invertible `d = 3` and `d = 4` simplices and arbitrary symmetric zero-diagonal rational squared-link variations `ds`; (2) certify the algebraic geometric bridge connecting `T_{ij}` and `P_{ij}` to dihedral angle variations `H_{ij} d theta_{ij}` via Jacobi's `2 x 2` complementary minor identity `((d - 2)!)^2 H_{ij}^2 = det(G) P_{ij}`; (3) compute the exact `4 x 4` fixed-boundary internal squared-link Regge Hessian `K` (exterior boundary term included) on the origin stellar subdivision of `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)` and determine its translation gauge kernel and quotient rank.
- **Comparison class:** Arbitrary nondegenerate rational `d`-simplices (`d = 3, 4`, and general `d`) with invertible Gram matrix `G`, symmetric zero-diagonal rational tangent jets `SqJet d`, and the 4-sub-tetrahedron fixed-boundary stellar subdivision (`outer s = 8`, `internal s_i = 3`).
- **Cost measure:** Pure rational field operations over `Q` (zero square roots required in `T_{ij}` or `K`), kernel dimension `dim ker K = 3`, and quotient rank `rank K = 1`.

## 3. Checked Results (`WitnessedDifference.CayleyMengerSchlafli`)

1. **Barycentric-gradient Gram matrix `B` and tangent `dB` (`baryGram_symm`, `baryGram_row_sum_zero`, `baryGram_col_sum_zero`, `dGinv_symm`, `dGinv_product_rule`):**
   - Extending `G^{-1}` on `{1, ..., d}` by zero row/column sums produces the symmetric `(d + 1) x (d + 1)` matrix `B = (b_{ij})` satisfying `sum_j b_{ij} = 0` and `sum_i b_{ij} = 0`.
   - Defining `d(G^{-1}) = -G^{-1} (dG) G^{-1}` satisfies the exact matrix product rule `dG * G^{-1} + G * d(G^{-1}) = 0`, and its barycentric extension `dB` inherits symmetry and zero row/column sums.
2. **All-dimension and explicit `d = 3, 4` radical-free rational Schlafli cancellation (`schlafliT_diag_zero`, `schlafliT_symm`, `schlafli_upper_sum_zero`, `schlafli_rational_d3`, `schlafli_rational_d4`):**
   - For `P_{ij} = b_{ii} b_{jj} - b_{ij}^2` and `T_{ij} = db_{ij} - (b_{ij} / 2)(db_{ii} / b_{ii} + db_{jj} / b_{jj})`, `T_{ii} = 0`, `T_{ji} = T_{ij}`, and summing over all `0 <= i < j <= d` yields **`sum_{0 <= i < j <= d} T_{ij} = 0` identically in pure `Q`**, specialized explicitly to the `6` hinges of any `d = 3` tetrahedron (`schlafli_rational_d3`) and the `10` hinges of any `d = 4` 4-simplex (`schlafli_rational_d4`).
3. **Algebraic geometric bridge and Jacobi hinge-content identity (`schlafli_cosSq_add_sinSq`, `schlafli_dCosSq`, `jacobi_complementary_minor_2x2`, `reindexMat_sq`, `det_reindexMat_sq`, `reindex_gramMat_eq`, `matMul_inv3_right`, `hinge_content_sq_d3_12`, `hinge_content_sq_d4_12`, `schlafli_bridge_dTheta`, `schlafli_geometric_sum_zero`):**
   - `cos^2 theta_{ij} + sin^2 theta_{ij} = 1` with `cos^2 theta_{ij} = b_{ij}^2 / (b_{ii} b_{jj})` and `sin^2 theta_{ij} = P_{ij} / (b_{ii} b_{jj})`, and the exact rational first-order jet derivative `d(cos^2 theta_{ij}) = 2 (b_{ij} / (b_{ii} b_{jj})) T_{ij}`.
   - General `2 x 2` Jacobi complementary minor identity (`jacobi_complementary_minor_2x2`) plus unimodular base-vertex reindexing (`reindex_gramMat_eq`, `(det U_p)^2 = 1`) establishes `((d - 2)!)^2 H_{ij}^2 = det(G) P_{ij}` for every invertible `d = 3` tetrahedron (`T.s 0 3 = det(G) P_{12}`) and `d = 4` 4-simplex (`det(G_{tri(0,3,4)}) = det(G) P_{12}`).
   - Under `SchlafliAngleBridge` (any scalar host supplying positive roots `sqrt(b_{ii})`, `sqrt(P_{ij})`, `volFactor = sqrt(det G)/(d - 2)!`, and the chain rule `-sin theta d theta = d(cos theta)`), `d theta_{ij} = T_{ij} / sqrt(P_{ij})`, `H_{ij} d theta_{ij} = volFactor * T_{ij}`, and **`sum_{0 <= i < j <= d} H_{ij} d theta_{ij} = 0`**.
4. **Fixed-boundary origin-stellar Regge squared-link Hessian (`stellar_outer_geometry`, `stellarSubTet_inv3`, `stellarSubTet_gram_inv_and_P`, `stellarSubTet_T23`, `stellarLinkTSum_eq`, `stellar_radical_cancellation`, `stellar_radical_cancellation_qrad3`, `stellarHessian_all_quarter`, `stellar_kernel_iff_sum_zero`, `stellar_translation_modes_span_kernel`, `stellar_quotient_rank_one`):**
   - Outer vertices `(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)` have outer squared links `8` and internal squared links `s_i = 3` from the origin.
   - Each sub-tetrahedron has `det(G) = 16`, `G^{-1}_{ii} = 1/2`, `G^{-1}_{ij} = 1/4`, `P_{23} = 3/16` (`det(G) P_{23} = 3 = s_i`), and exact rational hinge summand `T_{23} = -(2 dp + 3 dq + 3 dr) / 16`.
   - Summing across the 3 sub-tetrahedra sharing internal link `i` gives `-(3 / 8)(ds_0 + ds_1 + ds_2 + ds_3)`. The `sqrt(3)` radicals in `1 / (2 sqrt(s_i))` and `1 / sqrt(P_{23}) = 4 / sqrt(3)` cancel non-vacuously inside `QuadExt 3` (`stellar_radical_cancellation`, explicitly witnessed at `r = QuadExt.qrad 3` in `stellar_radical_cancellation_qrad3` with `quadInv (2 * r) = ok (0, 1/6)`, `quadInv r = ok (0, 1/3)`, and `-u_1 * (4 * u_2) = -(2 / 3)`), yielding:
     - **All 16 entries of `K` equal `1 / 4` (`K = (1 / 4) 1 1^T`, radian units)**;
     - **3 linearly independent interior-vertex translation gauge modes** `ds_i = -2 (v_i . w)` spanning the full 3-dimensional hyperplane `ker K = {v : v_0 + v_1 + v_2 + v_3 = 0}`;
     - **Quotient rank `1`** (`K_{00} = 1 / 4 != 0` while every `2 x 2` minor vanishes identically).

## 4. Explicit Assessment of `OWE-10701` Part (a)

Cross-checked directly against `dag/derivations/03_finite_obstruction/gravity/der_12700_box_regge_action.md` (note: `wdp_continuum_gravity_owed.md` does not exist in `omega_codex`; `OWE-10701` is recorded on `DER-12700`, and part `(b)` was addressed by `WitnessedDifference.FiniteGravityObstructions`):
- **What `DER-15011` resolves for `OWE-10701` part (a):** The entire radical-free rational algebraic core of the Schlafli identity in `d = 3` and `d = 4` (`sum_{0 <= i < j <= d} T_{ij} = 0` in pure `Q`), the exact Jacobi hinge-content identity `((d - 2)!)^2 H_{ij}^2 = det(G) P_{ij}`, the algebraic reduction from `sum T_{ij} = 0` to `sum H_{ij} d theta_{ij} = 0` via `SchlafliAngleBridge`, and the exact fixed-boundary stellar Regge Hessian `K = (1/4) 1 1^T` with its 3D translation gauge kernel and quotient rank `1` are all mechanized constructively under `S0_lean_core_host` alone.
- **Status of `OWE-10701` part (a): KEPT OPEN (narrowed).** `S0_lean_core_host` does not construct the real numbers, real square roots across arbitrary simplices, or differentiable `arccos` realizing the `SchlafliAngleBridge` chain rule `-sin(theta) d theta = d(cos theta)` as an analytic derivative on a general multi-simplex Regge triangulation. Therefore `OWE-10701` part (a) is **not retired** here; its remaining open obligation is narrowed strictly to supplying that analytic differentiable-angle host realizing `SchlafliAngleBridge` on multi-simplex triangulations.

## 5. Exact Rust Replay and Killed Mutation Checks

In `test_cayley_menger_schlafli::der_15011_rational_schlafli_d3_d4_stellar_hessian_and_mutation1`:
- Verified `t_sum == 0` and `all_hinge_jacobi_match == true` on asymmetric nondegenerate rational `d = 3` (`6` hinges) and `d = 4` (`10` hinges) simplices under asymmetric rational tangent jets.
- **Killed Oracle Mutation #1 (normal sign flip):** Flipping the sign of the normalization term in `T_{ij}` breaks `t_sum == 0` on both `d = 3` and `d = 4`.
- Verified all 16 entries of the stellar Regge Hessian equal `1 / 4`, all 3 translation gauge modes lie in `ker K` with verified `3 x 3` minor rank `3`, `K_{00} = 1 / 4`, and all `2 x 2` minors vanish.
- Verified Lean statement mutations `M02` (`sumUpper = 1`) and `M03` (`stellarHessian i j = 1 / 2`) fail compilation under `OMEGA_TEST_LEAN_MUTATIONS=1`.

## 6. Claim Hygiene Summary

1. **What this artifact supports:** Exact radical-free rational Schlafli cancellation `sum T_{ij} = 0` for all invertible `d = 3, 4` simplices over `Q`, exact Jacobi hinge-content matching `((d - 2)!)^2 H_{ij}^2 = det(G) P_{ij}`, algebraic reduction under `SchlafliAngleBridge`, exact `K = (1/4) 1 1^T` stellar Regge Hessian with 3D translation null space and quotient rank `1`, and strict narrowing of `OWE-10701` part (a).
2. **What it does not support:** Retirement of `OWE-10701` part (a), analytic `arccos` differentiation inside `S0_lean_core_host`, or nonlinear continuum Einstein-Hilbert dynamics.
3. **Narrowest defensible claim:** Under `S0_lean_core_host`, the algebraic Schlafli identity in `d = 3, 4` and the fixed-boundary origin-stellar squared-link Regge Hessian `K = (1/4) 1 1^T` (3 translation null modes, quotient rank `1`, radian units) are certified purely in `Q`, leaving only the analytic differentiable-angle realization of `SchlafliAngleBridge` open on `OWE-10701` part (a).
4. **Next test needed:** Separate global topological convergence, shape-regular vs small-distortion local curvature refinement, and extrinsic Schwarz lantern area divergence in `DER-15012`.
