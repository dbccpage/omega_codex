# Phase Kernels and Classical-Branch Residual Extensions (`DER-11510`..`DER-11514`, Discharging `OWE-9501`, `OWE-9503`, `OWE-9504`, `OWE-3012`..`OWE-3018` and Narrowing `OWE-9502`)

## Source and Scope

- Lean modules and receipts:
  - `fm/lean/Math/PhaseKernels/RootOrderAllModuli.lean` (`dag/derivations/10_finite_qm_core/phase_kernels/root_order_all_moduli/evidence/lean.json`)
  - `fm/lean/Math/PhaseKernels/PlaceQuadraticCalculus.lean` (`dag/derivations/10_finite_qm_core/phase_kernels/place_quadratic_calculus/evidence/lean.json`)
  - `fm/lean/Math/PhaseKernels/DestinationCost.lean` (`dag/derivations/10_finite_qm_core/phase_kernels/destination_cost/evidence/lean.json`)
  - `fm/lean/Math/PhaseKernels/QiMatrixCayley.lean` (`dag/derivations/10_finite_qm_core/phase_kernels/qi_matrix_cayley/evidence/lean.json`)
  - `fm/lean/Math/PhaseKernels/ClassicalBranchResidual.lean` (`dag/derivations/10_finite_qm_core/phase_kernels/classical_branch_residual/evidence/lean.json`)
- Rust kernels and check: `code/rust/src/spine/information/phase_kernels/{root_order_all_moduli,place_quadratic_calculus,destination_cost,qi_matrix_cayley,classical_branch_residual}.rs`, `code/rust/checks/checks_g07/tests/test_phase_kernels_m5_extensions.rs`.

## Results Checked on Terms

1. **`DER-11510` (`OWE-9501`, Root-order forcing across all moduli `M >= 1`)**:
   - At `N = 2`, for every modulus `M >= 1` over a domain with `1 + 1 != 0`, `[0, c1]` keeps mass iff `4 | M` and `c1 in {M/4, 3M/4}`, and `1 + z^(2 c1) = 0` (`n2_mass_keeping_iff_order_four`, `n2_self_compose_diag_zero`).
   - At odd prime `p`, Newton forward differences in characteristic `p` (`reciprocal_shift_rigidity`), prime-to-`p` elimination (`prime_to_p_eliminated`), coset single-spike quotienting (`coset_quotient_single_spike`), and odd-prime cyclic telescoping (`odd_prime_cyclic_product_pins_subgroup`) force `p | M` and restrict `z^(c(x))` to the order-`p` subgroup `z^(M/p)`.
   - At `N = 4`, for every even modulus `M = 2 q` (`q >= 1`, including odd `q` where `4` does not divide `M`), `[0, 0, 0, q]` keeps mass (`n4_even_modulus_rival`).
2. **`DER-11511` (`OWE-9502`, General place-indexed degree-2 cost on `Z/p`)**:
   - For `e(y, x) = alpha(y) x^2 + beta(y) x y + gamma(y) y^2 + delta(y) x + eps(y) y + zeta(y) - v(x)`, distinct rows pair to zero iff `alpha` is constant mod `p` and `y -> beta(y) y + delta(y) mod p` is a bijection (`place_quad_mass_keeping_iff`); non-uniform `beta = [0, 1, 1]` at `p = 3` keeps mass (`nonuniform_beta_witness_p3`).
3. **`DER-11512` (`OWE-9503`, Destination-indexed quadratic cost on `Z/p`)**:
   - For `K(y, x) = z^(alpha(x) (x - y)^2)`, character projection over `d < p` plus finite pigeonhole establishes mass-keeping iff `alpha(x) == alpha(0) mod p` and `alpha(0) != 0 mod p` (`dest_mass_keeping_iff`).
4. **`DER-11513` (`OWE-9504`, Exact `n x n` matrix Cayley unitary step over `Q(i)`)**:
   - For every `n x n` Hermitian matrix `H` over `Q(i)` and rational half-step `s`, `I + i s H` has zero kernel (`plus_kernel_trivial`), Gauss-Jordan elimination produces an exact inverse (`gaussJordan_right_inv`, `gaussJordan_left_inv`), `U = (I - i s H)(I + i s H)^(-1)` is unitary (`cayley_unitary_left`, `cayley_unitary_right`, `cayley_preserves_norm`), and first-order Euler stepping strictly increases norm whenever `dt != 0` and `H psi != 0` (`euler_step_norm_identity`).
5. **`DER-11514` (`OWE-3012`..`OWE-3018`, Classical-branch residual and Madelung identity)**:
   - Over any differential `Q(i)`-algebra `QiDiffAlg R n`, coupled Madelung identity (`madelung_coupled_identity`) splits the Schrodinger residual into Hamilton-Jacobi `H`, continuity `C`, and Bohmian curvature numerator `S[a] = -(hbar^2 / (2 m)) Delta a`.
   - Exact classicality under `H = 0, C = 0` holds iff `S[a] = 0` (`exact_classicality_iff_bohm_zero`), satisfied by constant-amplitude plane waves (`plane_wave_zero_bohm`) and violated at `x = 0` by the inhabited formal Gaussian series `gaussSeries sigma` in `Q(i)[[x]]` (`series_gaussian_rest_origin_ratio`: `S[a](0) = -hbar^2 / (4 m sigma^2) != 0`).
   - Translation-invariant converse `OWE-9500` (whether mass-keeping forces a quadratic step cost at every odd prime) and self-composition iterates in `OWE-9502` remain explicitly open.

## Claim Hygiene Summary

1. **What it supports**: Discharge of discrete/algebraic phase-kernel obligations `OWE-9501`, `OWE-9503`, `OWE-9504` and differential-algebra residual obligations `OWE-3012..3018`, plus degree-two place-indexed mass-keeping classification toward `OWE-9502`, in Lean 4.33 core and zero-float Rust.
2. **What it does not support**: Discharge of `OWE-9500`, full self-composition classification in `OWE-9502`, or continuum PDE convergence.
3. **Narrowest defensible claim**: All five `PhaseKernels` Lean modules check within `{propext, Quot.sound}` and match exhaustive/algebraic Rust checks in `test_phase_kernels_m5_extensions`.
4. **Next test needed**: Test degree-three step costs on `Z/7` against `OWE-9500` and extend self-composition classification on `OWE-9502`.
