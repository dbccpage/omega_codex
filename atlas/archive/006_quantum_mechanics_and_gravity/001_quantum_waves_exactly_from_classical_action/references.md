# References for the classical-action paper and note

AuthorityEffect: None.

This page is the companion of [classical_action_waves.md](classical_action_waves.md) and [note_to_the_authors.md](note_to_the_authors.md). Those two pages name no implementation file. This page identifies their technical evidence. Each claim has a row: click the record for the statement and its limits, the Lean file for the proof, the code for the computation.

Statuses are those of [`dag/derivation_dag.json`](../../../../dag/derivation_dag.json). This page changes none of them. The record pages below are marked as awaiting human review.

## How to rerun each kind of evidence

The evidence links require repository access. The note offers the material on request; a commit pin is not a public archive. Nothing has been published by this review.

No single command reruns everything. The following commands cover different kinds of evidence. Paths are from the repository root unless a row says otherwise.

| Evidence | What it covers | Command | What it does not cover |
| --- | --- | --- | --- |
| Lean and Rust replay | The four Lean modules of this repository cited below (`ClassicalActionWave`, `VarietyFisher`, `ClassicalActionCounterexamples`, `VarietyGraph`) with their axiom reports, and the Rust crates `classical_action_wave`, `variety_fisher`, `variety_graph` | `cd code/rust && cargo run --offline --release -p least_action_replay -- --lean /path/to/lean-4.35.0/bin/lean` ([what the receipts bind](../../../../dag/derivations/evidence/least_action/README.md)) | No Python. It runs none of the symbolic checks and nothing in omega_codex |
| Symbolic checks on explicit functions | The 27 checks of the classical-action-wave checker, with a rebuild of `ClassicalActionWave.lean` | `python dag/derivations/evidence/classical_action_wave/verify.py --lean-bin /path/to/lean-4.35.0/bin/lean` ([details](../../../../dag/derivations/evidence/classical_action_wave/README.md)); needs SymPy | The normalised Gaussian check, which is the next row |
| Normalised Gaussian counterexample | 20 checks: the original 13 Gaussian checks (integral 1, both classical residuals zero, residual in closed form and not zero, the path integral (2.6), the exact spreading solution, its density proved equal to the closed form for all $x$ and $t$, integral 1 at every $t$, the peak, and the affine-amplitude integral), plus the stationary oscillator Gaussian, finite-move ratio and sign witnesses, the two complex-action identities for the October follow-up (one and three dimensions), and two witnesses for their scope (bilinear gradient square; local logarithm) | `python -I dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py`; needs SymPy. To compare with the committed record: add `--check-receipt dag/derivations/evidence/classical_action_wave/gaussian_normalised_counterexample_receipt.json` | Not run by `verify.py`. Its [receipt](../../../../dag/derivations/evidence/classical_action_wave/gaussian_normalised_counterexample_receipt.json) binds the script bytes, the pinned list of 20 check names and their results; it binds no Lean file |
| Two independent symbolic checks | The harmonic class of the paper's examples; the Euler-Lagrange expression of the Fisher term | `python -I dag/derivations/20_continuum_interface/checks/caw-paper-examples-harmonic-class.py` and `python -I dag/derivations/20_continuum_interface/checks/var-fisher-variation-is-bohm-potential.py` | |
| Finite Fisher census (omega_codex) | The ring-step cases, the three ways of writing the sum, the exact derivative in $\rho_j$ at 5994 sites, the family $(M, M+1, M, M-1)$ | In a checkout of omega_codex at the pinned commit: `python3 scripts/check_discrete_fisher.py` | Bounded: rings of 3 to 6 points, entries 1 to 3 |
| Finite Fisher Lean proofs (omega_codex) | The 26 theorems of `DiscreteFisher.lean`, Lean core only, axioms `propext` and `Quot.sound` | In the same checkout, Lean 4.33.0: `python3 scripts/check_primitive_difference.py --module WitnessedDifference.DiscreteFisher --receipt docs/wdp_discrete_fisher_verification.json` (rerun here on 2026-11-12: the receipt it writes has the SHA-256 in the pin table below) | No theorem about a derivative in $\rho_j$; the quotient of part D2 is computed by the census |

Lean version of this repository: [`lean4/lean-toolchain`](../../../../lean4/lean-toolchain). Axioms used by its Lean modules: `propext`, `Classical.choice`, `Quot.sound`, and no others.

### The omega_codex pin

Every omega_codex link on this page points at commit `4b8b0eaaf21a5e259bf140065264485a9bd4fc98`, not at a moving branch. SHA-256 of the files at that commit:

| File | SHA-256 |
| --- | --- |
| [`fm/lean/Math/WitnessedDifference/DiscreteFisher.lean`](https://github.com/dbccpage/omega_codex/blob/4b8b0eaaf21a5e259bf140065264485a9bd4fc98/lean4/WitnessedDifference/DiscreteFisher.lean) | `4d95a4c374cf61ade34773dccaf277a58f780d78c9a4bf72461a828a3094780a` |
| [`docs/wdp_discrete_fisher_verification.json`](https://github.com/dbccpage/omega_codex/blob/4b8b0eaaf21a5e259bf140065264485a9bd4fc98/docs/wdp_discrete_fisher_verification.json) (theorem receipt: 26 theorems, Lean 4.33.0) | `73b0bad72b52631b8bd4fdcbf698fa0e15971a4649910d0fff57e2532763c393` |
| [`scripts/check_discrete_fisher.py`](https://github.com/dbccpage/omega_codex/blob/4b8b0eaaf21a5e259bf140065264485a9bd4fc98/scripts/check_discrete_fisher.py) | `84982e67bd56d997578f1c685ee2aa0606ae0f3c84f97848e3a54e68fbc21620` |
| [`docs/wdp_discrete_fisher.md`](https://github.com/dbccpage/omega_codex/blob/4b8b0eaaf21a5e259bf140065264485a9bd4fc98/docs/wdp_discrete_fisher.md) | `5c81778ef864ba02430ef6a15a487ce8be709d6cfd380201dde5c22d19f570af` |
| [`fm/lean/Math/WitnessedDifference/LeibnizianGraph.lean`](https://github.com/dbccpage/omega_codex/blob/4b8b0eaaf21a5e259bf140065264485a9bd4fc98/lean4/WitnessedDifference/LeibnizianGraph.lean) | `5d015a8eb62a022b4c09a2a421c9ba74c4c503319e44fe34eacfe08c1ca22ae8` |
| [`docs/wdp_leibnizian_graph_verification.json`](https://github.com/dbccpage/omega_codex/blob/4b8b0eaaf21a5e259bf140065264485a9bd4fc98/docs/wdp_leibnizian_graph_verification.json) (theorem receipt) | `8054820861e4ddf1515a861fea346134e03878cf22cae9c6c9ecee9fac612b20` |

The receipt records the SHA-256 of the Lean source it checked, and that value equals the first row.

## Every computed claim of the paper and the check that runs it

Each claim the paper tags **Witnessed**, with the named check that produces it. "CAW checker" is `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`, run by `verify.py`.

| Paper | Witnessed claim | Check |
| --- | --- | --- |
| 2 | Identity for arbitrary functions | CAW checker: `identity_1d`, `identity_3d` |
| 4 | Examples with harmonic amplitude | CAW checker: `point_source_1d`, `point_hole_3d`, `constant_amplitude_1d`, `oscillator_point_source_1d`, `free_kernel_2d`; `dag/derivations/20_continuum_interface/checks/caw-paper-examples-harmonic-class.py` |
| 4 | Stationary radial wave in two dimensions is not exact | CAW checker: `stationary_outgoing_radial_2d` |
| 5 | Normalised Gaussian: integral 1, classical equations, residual, not zero | `gaussian_normalised_counterexample_check.py`: `normalised_density_has_integral_one`, `normalised_gaussian_at_rest_classical_equations`, `normalised_gaussian_at_rest_schrodinger_residual`, `normalised_gaussian_at_rest_density_is_path_integral_2_6` |
| 5 | Exact spreading solution: solves the equation from the same wave; density equal to the closed form for all $x$, $t$; integral 1 at every $t$; peak | same file: `spreading_solution_solves_schrodinger_from_the_same_wave`, `spreading_density_equals_closed_form_for_all_x_and_t`, `spreading_density_has_integral_one_and_decaying_peak`; `sample_points_agree_and_do_not_replace_the_proof` is the regression and its negative control |
| 3 | Integral of $(ux+v)^2$ over $[-R,R]$ | same file: `affine_amplitude_has_unbounded_square_integral` |
| 5 | Constant-start case | CAW checker: `constant_start_classical_evolution`, `constant_start_residual_closed_form`, `constant_start_density_is_path_integral_2_6` |
| 6 | Two failing branches whose sum is exact | CAW checker: `branch_residuals_cancel` |
| 6 | Reflection sign between two walls | CAW checker: `box_equal_amplitudes_give_cos_cos`, `box_reflection_sign_gives_sin_sin` check k=1. The paper gives the separate factorization for all positive integer k |
| 6 | Step matching | CAW checker: `step_printed_system_has_no_solution`, `step_corrected_flux_still_no_solution`, `step_textbook_coefficients`, `step_evanescent_real_amplitudes_fail` |
| 6 | Quaternion chain rule | CAW checker: `quaternion_exp_closed_form`, `quaternion_chain_rule_fails` |
| 9, D1 on rings | Step formula in 29970 cases; only constant rings have every second difference zero | omega_codex `check_discrete_fisher.py`: `ring_step_cases`, `ring_step_failures`, `flat_rings_not_constant` |
| 9, D2 | First-order coefficient in $\rho_j$ (tangent over the rationals, entries positive) equals $-4L_j/a_j$ for $4G$ at 5994 sites | same: `slope_cases`, `energy_slope_failures`. The finite-move and sign witnesses are now also checked by the Gaussian scope checker: `finite_density_coefficient_differs_from_finite_move_ratio` and `density_alone_does_not_determine_signed_amplitude_energy` |
| 9, derivative of the other two forms | 666 of 5994 sites each; agreement on constant rings; the three fractions | same: `forward_slope_equals_target`, `mean_slope_equals_target`, `forward_slope_differs_on_constant_rings`, `mean_slope_differs_on_constant_rings`, `family_relative_difference_at_j1` |
| 11 | Graph census through seven vertices: 144 connected asymmetric simple graphs up to isomorphism at seven vertices | Rust crate `variety_graph`, run by the Lean and Rust replay (the seven-point census is one of its `--ignored` release tests) |
| 12 | Chain rule for a position-dependent time | CAW checker: `composed_time_chain_rule`; nonzero position gradient alone does not imply nonzero Laplacian |
| 12 | Exact stationary wave need not have harmonic amplitude | Gaussian scope checker: `stationary_gaussian_is_exact_without_harmonic_amplitude` |
| 12 | Follow-up equation: $S[e^{iW/\hbar}]=-K[W]e^{iW/\hbar}$ for an unspecified complex $W$, with the bilinear square $\nabla W\cdot\nabla W=\sum_j(\partial_jW)^2$; fails without the second-derivative term | Gaussian scope checker: `complex_action_equation_is_schrodinger_equation_1d_and_3d` |
| 12 | $K[\varphi-i\hbar\ln a]=(H+Q)-i\hbar C/(2a^2)$ and $Q=-(\hbar^2/2m)(\Delta\ln a+|\nabla\ln a|^2)$ | Gaussian scope checker: `complex_action_equation_splits_into_changed_pair_1d_and_3d` |
| 12 | The gradient square is bilinear: for the oscillator ground state $W=-\hbar\omega t/2+im\omega x^2/2$ the bilinear form gives $K[W]=0$, the conjugated form gives $m\omega^2x^2$ | Gaussian scope checker: `complex_action_gradient_square_is_bilinear_not_hermitian` |
| 12 | The logarithm is local: $\psi=x+iy$ off the axis solves the free equation, is nowhere zero, and $\oint d\psi/\psi=2\pi i$ | Gaussian scope checker: `nonvanishing_wave_need_not_have_single_valued_action` |
| Review | Receipt refusal controls | `python -I -m pytest -q dag/derivations/evidence/classical_action_wave/checks/test_gaussian_receipt.py dag/derivations/evidence/classical_action_wave/checks/test_verify_input_binding.py` |

## Paper section to record, proof and code

In the Lean files the Schrödinger and Hamilton–Jacobi residuals are defined as twice the expressions printed in the paper, so the checked identity reads $a\,S=E\,(i\hbar C-a^2H+\tfrac{\hbar^2}{m}a\,\Delta a)$. It is the paper's identity multiplied by 2; continuity is not doubled. Translating back uses division by 2, valid for the supplied real/complex function interpretation. The generic ring theorem itself does not assume a real-function model.

The exactness equivalences additionally require units for amplitude, phase, mass and hbar. The Gaussian nonzero theorem assumes the coordinate and constant derivative laws, inverse elements and 2 != 0; nonzero denotes a ring element/function, not a value nonzero at every position. The Fisher theorem proves a prescribed Euler–Lagrange algebraic expression; the integrals and boundary terms in the paper's explicit action are supplied.

| Paper | Claim | Record | Lean | Other evidence |
| --- | --- | --- | --- | --- |
| 2 | Residual identity, one and three dimensions | [TFQ-2623](../../../../dag/derivations/20_continuum_interface/tfq_2623_caw_schrodinger_residual_identity.md) | [`ClassicalActionWave.lean`](../../../../lean4/ClassicalActionWave.lean): `residual_identity`, `residual_identity3` | [`classical_action_wave_check.py`](../../../../dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py); Rust [`classical_action_wave`](../../../../code/rust/src/classical_action_wave), record [TFQ-2652](../../../../dag/derivations/20_continuum_interface/tfq_2652_caw_residual_engine_rust.md) |
| 3 | Theorem A: exact iff $\Delta\sqrt\rho=0$ | [TFQ-2624](../../../../dag/derivations/20_continuum_interface/tfq_2624_caw_exactness_iff_harmonic_amplitude.md) | same file: `schrodinger_iff_amplitude_flat`, `schrodinger_iff_amplitude_harmonic3`, `residual_under_classical_equations` | |
| 4 | The paper's examples have harmonic amplitude | [TFQ-2627](../../../../dag/derivations/20_continuum_interface/tfq_2627_caw_paper_examples_harmonic_class.md) | none | [`caw-paper-examples-harmonic-class.py`](../../../../dag/derivations/20_continuum_interface/checks/caw-paper-examples-harmonic-class.py) |
| 5 | Lemma 3.1 as printed | [TFQ-2625](../../../../dag/derivations/20_continuum_interface/tfq_2625_caw_lemma_3_1_as_stated.md) | | |
| 5 | Gaussian ensemble at rest | [TFQ-2650](../../../../dag/derivations/20_continuum_interface/tfq_2650_caw_lemma31_gaussian_counterexample_lean.md) | [`ClassicalActionCounterexamples.lean`](../../../../lean4/ClassicalActionCounterexamples.lean): `gaussian_classical_equations`, `gaussian_residual`, `gaussian_residual_ne_zero` | [`dag/derivations/evidence/least_action/classical_action_counterexamples`](../../../../dag/derivations/evidence/least_action/classical_action_counterexamples); [`gaussian_normalised_counterexample_check.py`](../../../../dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py) for the density of integral 1. The Lean statements are for any amplitude obeying the Gaussian derivative rule, so they cover the normalised one |
| 5 | Constant-start case (conditional) | [TFQ-2651](../../../../dag/derivations/20_continuum_interface/tfq_2651_caw_lemma31_constant_start_lean.md) | same file: `cs_classical_equations`, `cs_residual`, `cs_residual_ne_zero` | |
| 6 | Branch sums | [TFQ-2626](../../../../dag/derivations/20_continuum_interface/tfq_2626_caw_branch_sum_of_exact_branches.md) | `ClassicalActionWave.lean`: `residual_add`, `residual_sum`, `branch_sum_solves`, `branch_sum_solves_iff` | |
| 6 | Reflection sign between two walls | [TFQ-2635](../../../../dag/derivations/20_continuum_interface/tfq_2635_caw_box_example_reflection_sign.md) | none | symbolic check above |
| 6 | Step matching | [TFQ-2628](../../../../dag/derivations/20_continuum_interface/tfq_2628_caw_step_barrier_matching.md) | none | symbolic check above |
| 6 | Quaternion chain rule | [TFQ-2629](../../../../dag/derivations/20_continuum_interface/tfq_2629_caw_quaternion_action_chain_rule.md) | none | symbolic check above |
| 6 | Collapse; Born rule | [TFQ-2630](../../../../dag/derivations/20_continuum_interface/tfq_2630_caw_collapse_as_density_update.md), [TFQ-2631](../../../../dag/derivations/20_continuum_interface/tfq_2631_caw_born_rule_retained.md) | none | read from the source |
| 6 | Bell and spinor section | [TFQ-2632](../../../../dag/derivations/20_continuum_interface/tfq_2632_caw_bell_spinor_detector.md) | none | not used in the paper |
| 6 | Relativistic sections; quantization and hydrogen | [TFQ-2633](../../../../dag/derivations/20_continuum_interface/tfq_2633_caw_relativistic_extensions.md), [TFQ-2634](../../../../dag/derivations/20_continuum_interface/tfq_2634_caw_quantization_and_coulomb.md) | none | not checked |
| 7 | Theorem B: exact with $Q$; residual $-Q\psi$ without | [TFQ-2649](../../../../dag/derivations/20_continuum_interface/tfq_2649_var_wave_exact_with_q_lean.md) | [`VarietyFisher.lean`](../../../../lean4/VarietyFisher.lean): `wave_exact_with_q`, `wave_exact_with_q3`, `residual_is_minus_q`, `residual_is_minus_q3` | |
| 8 | Theorem C: Euler–Lagrange expression of the Fisher term is $Q$ | [TFQ-2648](../../../../dag/derivations/20_continuum_interface/tfq_2648_var_fisher_el_is_q_lean.md), [TFQ-2644](../../../../dag/derivations/20_continuum_interface/tfq_2644_var_fisher_variation_is_bohm_potential.md) | same file: `fisher_el_eq_q`, `fisher_el_eq_q2`, `fisher_el_eq_q3` | [`var-fisher-variation-is-bohm-potential.py`](../../../../dag/derivations/20_continuum_interface/checks/var-fisher-variation-is-bohm-potential.py); Rust [`variety_fisher`](../../../../code/rust/src/variety_fisher) |
| 9, D1 | Amplitude step, exact | [omega_codex record of the discrete Fisher form](https://github.com/dbccpage/omega_codex/blob/4b8b0eaaf21a5e259bf140065264485a9bd4fc98/docs/wdp_discrete_fisher.md), nodes DER-336 and OWE-116 | [`DiscreteFisher.lean`](https://github.com/dbccpage/omega_codex/blob/4b8b0eaaf21a5e259bf140065264485a9bd4fc98/lean4/WitnessedDifference/DiscreteFisher.lean): `amp_step`, `first_order_zero_iff`, `amp_step_min_strict`, `energy_bump` (Lean core only; axioms `propext`, `Quot.sound`) | census, table above |
| 9, D2 | First-order density coefficient | same record | same file: `rho_step` gives the coefficient $2a_j$ of $\rho_j$; `amp_step` gives the coefficient of the sum. The ratio is not a Lean statement, and neither is the extension to rational entries or the positive branch | census: tangent over the rationals at 5994 sites, entries 1 to 3 |
| 9, D3 | Convergence to the continuum expression | same record (open items, OWE-116) | none | none; not established |
| 9 | Three cleared integer identities; quotient interpretation needs nonzero denominators | same record | same file: `mid_exact`, `forward_split`, `mean_split`, `mean_le` | census |
| 9 | Three ways of writing the sum: the derivative | same record | none | census only |
| 10 | Our own admissions | [TFQ-2657](../../../../dag/derivations/20_continuum_interface/tfq_2657_caw_least_action_admission_ledger.md), [TFQ-2658](../../../../dag/derivations/20_continuum_interface/tfq_2658_var_least_action_admission_ledger.md) | | [`admissions.json`](../../../../dag/derivations/evidence/least_action/classical_action_counterexamples/admissions.json), [`admissions.json`](../../../../dag/derivations/evidence/least_action/variety_fisher/admissions.json) |
| 10 | Smolin 2015: limit of many particles, Born rule, finite-number corrections | [TFQ-2643](../../../../dag/derivations/20_continuum_interface/tfq_2643_variety_smolin_2015.md), [TFQ-2645](../../../../dag/derivations/20_continuum_interface/tfq_2645_var_smolin_large_n_admissions.md), [TFQ-2646](../../../../dag/derivations/20_continuum_interface/tfq_2646_var_smolin_born_by_identification.md), [TFQ-2647](../../../../dag/derivations/20_continuum_interface/tfq_2647_var_smolin_finite_n_departures.md) | none | read from the source |
| 11 | Barbour and Smolin 1992: graph model | [TFQ-2640](../../../../dag/derivations/20_continuum_interface/tfq_2640_var_graph_leibniz_iff_asymmetric.md), [TFQ-2653](../../../../dag/derivations/20_continuum_interface/tfq_2653_var_graph_leibniz_iff_trivial_aut_lean.md), [TFQ-2654](../../../../dag/derivations/20_continuum_interface/tfq_2654_var_graph_no_connected_leibnizian_2_to_4_lean.md), [TFQ-2655](../../../../dag/derivations/20_continuum_interface/tfq_2655_var_graph_census_n7_rust.md) | [`VarietyGraph.lean`](../../../../lean4/VarietyGraph.lean): `leibnizian_iff_trivial_automorphisms`, `no_connected_leibnizian_2`, `_3`, `_4` | Rust [`variety_graph`](../../../../code/rust/src/variety_graph); omega_codex [record of the graph model](https://github.com/dbccpage/omega_codex/blob/4b8b0eaaf21a5e259bf140065264485a9bd4fc98/docs/wdp_leibnizian_graph.md), nodes DER-332 and OWE-111 |
| 11 | Barbour and Smolin 1992: action equals variety; continuum and quantum steps | [TFQ-2641](../../../../dag/derivations/20_continuum_interface/tfq_2641_var_action_equals_variety.md), [TFQ-2642](../../../../dag/derivations/20_continuum_interface/tfq_2642_var_bs_continuum_and_quantum_conjectures.md) | none | read from the source |
| 12 | The published exchange; the restricted claim; propagator obligations | [TFQ-2636](../../../../dag/derivations/20_continuum_interface/tfq_2636_caw_source_exchange_2026.md), [TFQ-2637](../../../../dag/derivations/20_continuum_interface/tfq_2637_caw_kernel_restricted_claim.md), [TFQ-2638](../../../../dag/derivations/20_continuum_interface/tfq_2638_caw_kernel_propagator_equivalence.md) | none | open |

The parent record with the full claim table is [TFQ-2622](../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).

## Our own version: section to record

The page [quantum_waves_from_classical_action.md](quantum_waves_from_classical_action.md) treats the same question as a paper of its own. Every computed or proved statement in it is one of the rows above, regrouped. This table maps its sections to those records.

| Section | Claim | Records | Lean and checks |
| --- | --- | --- | --- |
| 2 | Residual identity with nothing dropped | [TFQ-2623](../../../../dag/derivations/20_continuum_interface/tfq_2623_caw_schrodinger_residual_identity.md) | `ClassicalActionWave.lean`: `residual_identity`, `residual_identity3`; CAW checker |
| 3 | Theorem A; examples that pass and the two-dimensional $r^{-1/2}$ failure | [TFQ-2624](../../../../dag/derivations/20_continuum_interface/tfq_2624_caw_exactness_iff_harmonic_amplitude.md), [TFQ-2627](../../../../dag/derivations/20_continuum_interface/tfq_2627_caw_paper_examples_harmonic_class.md) | `schrodinger_iff_amplitude_flat`, `schrodinger_iff_amplitude_harmonic3`; `caw-paper-examples-harmonic-class.py`; CAW checker |
| 3 | Whole-line limit; normalised Gaussian at rest; spreading solution | [TFQ-2625](../../../../dag/derivations/20_continuum_interface/tfq_2625_caw_lemma_3_1_as_stated.md), [TFQ-2650](../../../../dag/derivations/20_continuum_interface/tfq_2650_caw_lemma31_gaussian_counterexample_lean.md) | `gaussian_residual_ne_zero`; Gaussian checker: `affine_amplitude_has_unbounded_square_integral`, `normalised_*`, `spreading_*` |
| 4 | Superposition; cancelling residuals; propagator obligations | [TFQ-2626](../../../../dag/derivations/20_continuum_interface/tfq_2626_caw_branch_sum_of_exact_branches.md), [TFQ-2637](../../../../dag/derivations/20_continuum_interface/tfq_2637_caw_kernel_restricted_claim.md), [TFQ-2638](../../../../dag/derivations/20_continuum_interface/tfq_2638_caw_kernel_propagator_equivalence.md) (open) | `residual_add`, `residual_sum`, `branch_sum_solves_iff`; CAW checker |
| 5 | Theorem B; Theorem C; the action | [TFQ-2649](../../../../dag/derivations/20_continuum_interface/tfq_2649_var_wave_exact_with_q_lean.md), [TFQ-2648](../../../../dag/derivations/20_continuum_interface/tfq_2648_var_fisher_el_is_q_lean.md), [TFQ-2644](../../../../dag/derivations/20_continuum_interface/tfq_2644_var_fisher_variation_is_bohm_potential.md) | `VarietyFisher.lean`: `wave_exact_with_q`, `wave_exact_with_q3`, `residual_is_minus_q`, `fisher_el_eq_q`, `fisher_el_eq_q2`, `fisher_el_eq_q3` |
| 5 | The same toll as one complex equation (the October follow-up's equation) | [TFQ-2636](../../../../dag/derivations/20_continuum_interface/tfq_2636_caw_source_exchange_2026.md) (source record only) | Gaussian checker: `complex_action_equation_is_schrodinger_equation_1d_and_3d`, `complex_action_equation_splits_into_changed_pair_1d_and_3d`, `complex_action_gradient_square_is_bilinear_not_hermitian`, `nonvanishing_wave_need_not_have_single_valued_action`; no Lean statement |
| 6 | Oscillator ground state: $H+Q=0$ without harmonic amplitude | [TFQ-2637](../../../../dag/derivations/20_continuum_interface/tfq_2637_caw_kernel_restricted_claim.md) | Gaussian checker: `stationary_gaussian_is_exact_without_harmonic_amplitude` |
| 7 | Finite version D1, D2, D3 | omega_codex record at the pin above | `amp_step`, `rho_step`; census; Gaussian checker: `finite_density_coefficient_differs_from_finite_move_ratio`, `density_alone_does_not_determine_signed_amplitude_energy` |
| 8 | Ledger of imports | [TFQ-2657](../../../../dag/derivations/20_continuum_interface/tfq_2657_caw_least_action_admission_ledger.md), [TFQ-2658](../../../../dag/derivations/20_continuum_interface/tfq_2658_var_least_action_admission_ledger.md) | admissions files above |
| 9 | Reflection sign; step matching | [TFQ-2635](../../../../dag/derivations/20_continuum_interface/tfq_2635_caw_box_example_reflection_sign.md), [TFQ-2628](../../../../dag/derivations/20_continuum_interface/tfq_2628_caw_step_barrier_matching.md) | CAW checker |
| 10 | Graph model; Smolin's Fisher term | TFQ-2640, TFQ-2653, TFQ-2654, TFQ-2655; TFQ-2643, TFQ-2645 | `VarietyGraph.lean`; Rust `variety_graph` |

The comparison table in its section 9 states what the 2026 paper claims and what this page adds. Its "Status here" column uses the same three tags; no row raises a DAG status.

## Limits of the recorded evidence

- No Lean statement here is about actual functions of real variables. The ring, its derivations and the phase-factor rule are supplied.
- The step from the finite tables of section 9 to the functions of section 8 is not attempted (part D3).
- No Lean theorem states the derivative of the finite sum in $\rho_j$; a cross-multiplied integer form of part D2 has been requested from the omega_codex project and is not yet there.
- The normalised Gaussian check has its own receipt, separate from `verification.json`. `verify.py` neither runs that check nor reads that receipt.
- The contract companions of `ClassicalActionWave.lean` and `ClassicalActionCounterexamples.lean` list the SHA-256 of TFQ-2622 and TFQ-2625 as those pages were when the assessments were recorded, before the Gaussian was normalised. Those entries are historical. They do not refer to the present text of the two pages, and no successor assessment has been recorded.
- The two complex-action identities of section 12 are exact symbolic computations for unspecified smooth functions with constant mass and no vector potential. The gradient square in them is the complex bilinear one; with a conjugated square the first identity is false. The passage from a wave to an action is local (a smooth logarithm must be chosen). They are not Lean statements and not DAG nodes. The follow-up's own theorems, its eigenvalue procedure and its worked examples were read and not checked.
- The one-dimensional consequence in section 3 of the paper (no normalised harmonic amplitude on the whole line) is a two-line argument on the page plus one computed integral. It is not a Lean statement and not a DAG node.

## Review of 2026-11-13

The findings and local validation are in [the external review](../../../../dag/derivations/overclaim/reviews/2026-11-13_classical_action_paper_external_review.md). No DAG status was raised. The omega_codex pin is unchanged; the pending coefficient lemma is not represented as available.

At the time of that review the published article was consulted through cached publisher text only (direct publisher access returned HTTP 403), and the October follow-up was not audited. Both gaps are closed by the source check recorded in the next section. The authors' original preprint [2405.06328v11](https://arxiv.org/html/2405.06328v11) provides the full equations with different numbering. The comments are by Vattay: [2605.02621](https://arxiv.org/html/2605.02621) and [2606.05197](https://arxiv.org/html/2606.05197). The authors' [September reply, version 5](https://arxiv.org/html/2605.20443v5), supplies the kernel/eigenwave and fixed-energy distinctions used in section 12.

The raw historical contract evidence remains historical. The new local run receipts record the runtime and source bytes actually checked; receipt currentness alone is not a fresh mathematical replay or an independent proof audit. The pinned finite-Fisher checker was rerun and its source, receipt and checker hashes matched this page; Lean 4.33.0 was unavailable, so the old theorem receipt is not represented as a new build. The classical-action verification receipt covers its own base module; the separate least-action Lean receipt covers the Gaussian and constant-start counterexample theorems.

## Source editions read on 2026-11-13

The PDFs were read from the source library of the omega_codex repository, folder `research/external_papers/relational/barbour_mit_qm/`, at commit `5dc977ab33192d4990aef70fe469245e9363a64c`. Nothing in that repository was changed.

| Source | File | SHA-256 |
| --- | --- | --- |
| Published article, Proc. R. Soc. A 482: 20250413 (25 pages) | `Lohmiller-Slotine_2026_quantum-waves-from-classical-action_ProcRSocA-482-20250413.pdf` | `22a5d0b25715578d2a157cc89a790ef6692ee37adf170f2c6a2132952dffce95` |
| Follow-up, arXiv:2609.14480 version 2 of 25 October 2026 (11 pages) | `Lohmiller-Slotine_2026_nonlinear-potentials_arXiv-2609.14480.pdf` | `f58ca7c3abf6ed1166b6ed9c798944539a12a40ccf1f234d0563ca9acccf7418` |
| Authors' reply, arXiv:2605.20443 | `Lohmiller-Slotine_2026_reply_arXiv-2605.20443.pdf` | `b61c111391d447664d4a819855d8a5d177a8351e156d42ff095d945c271c6ec2` |

What was compared, and the outcome (**Supplied**: a reading of the sources by one reader, not an independent audit):

- Published article against the premise table of section 5 of the paper: Theorem 2.4 (a Hamiltonian that is piecewise twice differentiable; equations 2.2 to 2.6; the sentence that the initial density of each element of the ensemble is normalised to its probability, the probabilities summing to 1), Lemma 3.1 and its printed proof, and Theorem 3.2. The table agrees with the printed text.
- Published article against the records of the worked examples: Example 3.7 (four branches of equal sign printed as a product of sines), Example 3.8 (matching conditions), Example 3.9 (oscillator kernel), Example 3.10 (quaternion coordinates and the rescaled time). The records agree with the printed text.
- Follow-up, read in full. Its abstract states that the earlier method "requires that the propagated classical square root density along each stationary action path is harmonic". It replaces the Hamilton–Jacobi equation by an equation with an added second-derivative term (its equation 5), notes that this equation is equivalent to the Schrödinger equation by a known transformation, reads the added term as the volumetric stress of a classical continuum, and states that the Bohm term is always zero in its Theorem 2. The two identities relating that equation to the present page are the rows marked 12 in the table of computed claims.

A review after the merge of this record (2026-11-13) reran the checker and its receipt, compared equation 5 of the follow-up with the arXiv text of version 2, and found two faults of statement, both repaired: the gradient square was printed with bars although the identity holds for the bilinear square only, and the passage from $\psi$ to $W$ was stated without saying that it is local. That review did not repeat the reading of the publisher's edition, which remains the reading of one reader.

No verdict of the paper changes. Theorem 3.2 is not refuted. Lemma 3.1 as printed still fails on its broad reading; the follow-up's abstract now states the requirement that the printed lemma omits. No DAG status was raised or lowered.

## Sources

- W. Lohmiller and J.-J. Slotine, "On computing quantum waves exactly from classical action", Proc. R. Soc. A 482: 20250413 (2026), [doi:10.1098/rspa.2025.0413](https://doi.org/10.1098/rspa.2025.0413).
- W. Lohmiller and J.-J. Slotine, preprint of the same article, arXiv:2405.06328.
- G. Vattay, comments, arXiv:2605.02621 and arXiv:2606.05197.
- W. Lohmiller and J.-J. Slotine, reply, arXiv:2605.20443 (versions 1 to 5).
- W. Lohmiller and J.-J. Slotine, "Exact computation of quantum wave functions for nonlinear potentials", arXiv:2609.14480 (version 2, 25 October 2026).
- L. Smolin, "Quantum mechanics and the principle of maximal variety", arXiv:1506.02938.
- J. Barbour and L. Smolin, "Extremal variety as the foundation of a cosmological quantum theory", arXiv:hep-th/9203041.
- E. Madelung, "Quantentheorie in hydrodynamischer Form", Z. Phys. 40, 322 (1927).
- D. Bohm, "A suggested interpretation of the quantum theory in terms of hidden variables. I", Phys. Rev. 85, 166 (1952).
