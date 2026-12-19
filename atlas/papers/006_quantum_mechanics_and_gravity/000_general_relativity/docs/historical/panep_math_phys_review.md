# Multi-Lens Technical, Physics, and Architecture Review: `experiments/general_relativity/`

**AuthorityEffect:** `None` (Read-only analytical audit inside `panep_math_phys_review.md`; code/Lean verification recorded from executed M3/M4 checks)  
**Date:** `2026-11-27`  
**Branch / Base:** `feat/gr-math-phys-review` off `5add6bb4b` + M3 remediations & M4 polish  
**Audited Scope (5 Directories + Rust Parity Reference):**

1. `experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/` (`28` files: `12` root, `13` `records/`, `3` `scripts/`, `8_proofs.lean` with `18` `#print axioms`-audited `NullConeAudit.*` theorems across `60` total `theorem` declarations)
2. `experiments/general_relativity/code/` (`30` `test_*.py` unit/integration suites alongside `conftest.py` passing `390/390`; `code/tests/e2e/` `8` suites with `137` tests at `78 passed, 59 failed`; `README.md`, `run_notebook.ps1`, `higgs_pure_linear_certificate.json`, `latest_ddc_trace.json`)
3. `experiments/general_relativity/src/gr_l1/` (`97` Python files, `1016` functions, `168` `Result`-returning functions, `294` `raise` statements, `0` `assert` statements, `228` public `Any` occurrences, `98` top-level `dict[...]`/`Dict[...]` returns, `0` Pydantic v2 wire DTOs)
4. `experiments/general_relativity/speculative/` (`9` Python modules + `speculative/llm.txt`; `12/12` `pytest`, `mypy --strict` `0` across `9` files, `ruff` `0`)
5. `experiments/general_relativity/lean4/` (`GR002.lean` + `16` audited `GR002.*` modules + `GR002/AxiomAudit.lean` + `6` root forwarding shims = `24` `.lean` files; `420` audited declarations, `0` `sorryAx`)
6. **Rust Parity Reference:** `code/rust/sciences/physics/relativity/general_relativity/` (`48` `.rs` files, crate `omega_general_relativity`, + `fixtures/regge_4d_receipt.json`; `0` PyO3 / `extern "C"` FFI exports; note legacy path `code/rust/src/omega_general_relativity/` is absent in this checkout)

**Quantitative & Tooling Snapshot (`feat/gr-math-phys-review`, M4 Verified Baseline):**

- `ruff check src code/tests speculative`: **PASS** (exit `0`).
- `mypy src/gr_l1/domain src/gr_l1/application src/gr_l1/entrypoints/claim_vs_reality_plots.py`: **PASS** (exit `0`, `84` source files).
- `mypy --strict speculative`: **PASS** (exit `0`, `9` source files).
- `importlinter`: **NOT INSTALLED** (exit `1`; `pyproject.toml:70-76` also omits `sympy` from `gr_l1.domain` forbidden modules).
- `pytest code/tests --ignore=code/tests/e2e`: **PASS** (`390 passed`, `30` `test_*.py` modules).
- `pytest speculative/test_speculative_physics.py`: **PASS** (`12 passed`).
- `pytest code/tests/e2e/test_e2e_gr_lean4.py`: **PASS** (`13 passed`).
- `pytest code/tests/e2e` (unfiltered): **78 passed, 59 failed** (`137` total; breakdown in §2.4).
- `lake build` & `lake env lean GR002/AxiomAudit.lean` (in `lean4/`): **PASS** (`31` jobs, `420` audited declarations across `16` `GR002.*` modules, `0` `sorryAx`).
- `lean 8_proofs.lean` & `scripts/gram_audit.py records/gram_example.json` (in `null_cone/`): **PASS** (exit `0`; `18` audited main theorems, `0` `sorryAx`).
- `8_checks.py` (`--selftest`, `--emit-receipt`) & `7_paper_rewritten_checks.py` (in `null_cone/`): **PASS** (`26/26` claims, `6/6` goals, `12/12` selftest traps, exit `0`; `32/32` rewritten checks, exit `0`; `records/check_execution_receipt.json`, `records/typed_claim_reviews.json` [`26/26`], `records/claim_dag.json`, and `records/claim_dag_validation_receipt.json` refreshed).

---

## Part I — `/panep-math-and-physics-prof`: Physics & Mathematics Review (KWIK / KWIO)

### 1.1 Landau Theoretical Minimum Gate (5 Directories)

| Claim Area | 1. INVARIANT (What Actually Holds) | 2. BOUNDARY (Declared Hypotheses & Carrier) | 3. WITNESS (Exact Certificate / Check) | 4. FALSIFIER (Counterexample / Obstruction) |
| --- | --- | --- | --- | --- |
| **Exact Quotient $L^1$ Repair** (`exact_lp.py`, `finite_obstruction.py`, `QuotientL1Duality.lean`) | For finite complex $d_0$ over $\mathbb{Q}$, $\min_\alpha \|\omega - d_0\alpha\|_1 \ge \langle \omega, w \rangle$ for all duals with $d_0^T w = 0, \|w\|_\infty \le 1$; Python Bland simplex certifies equality | Finite matrices over `Fraction` / `ExactRat.Q`; bounded feasible LP (`ExactL1Result`) | `exact_lp.py:324-493`; `QuotientL1Duality.lean:1-345` (`weak_lp_duality`, `zero_gap_optimality_sufficient`) | `bool`/non-finite inputs (`Err`), unbounded pivot loop (`max_iterations`), or unformalized strong LP duality existence in Lean 4 |
| **Simplicial Complex & Hodge** (`SimplicialComplex.lean`, `HodgeComplexGeneral.lean`, `HodgeSplitC3.lean`) | $\partial_{k-1}\partial_k = 0$, $\delta^1 \delta^0 = 0$, symmetric PSD Laplacians `lap0`/`lap1`/`lap2`, harmonic $\iff$ closed+coclosed, global $C_3$ split ratio $\le 7/3$ on $\mathbb{Q}^3\setminus\{0\}$ | Finite face-closed `FC V` and arbitrary $(m,n,k)$ `ExactRat.Q` matrices; $C_3$ fixed-cycle split bound | `ring3_h1_nontrivial` vs `tri3_h1_trivial`; `quadForm_lap1_decomp`; `hodge_split_global_ratio_le` | Rank-nullity, simplicial incidence binding inside `HodgeComplexGeneral`, orthogonal Hodge direct-sum existence, and general $C_n$ inflation remain unformalized |
| **Wigner $6j$ & Schläfli Cone** (`ponzano_regge_6j.py`, `ponzano_regge.py`, `PonzanoRegge6j.lean`) | Exact `Fraction` Racah sum; $S_4$ symmetries on integer `Admissible6j`; Roberts exterior $\cos(S_R + \pi/4)/\sqrt{12\pi V}$; 2-step discrete Schläfli path variation | Integer spins (exact) / half-integer log-factorial; strictly positive Cayley-Menger volume cone $V^2 > 0$ | `wigner_6j_exact`, `wigner_6j_float`, `evaluate_schlafli_path_bound`; `PonzanoRegge6j.lean` (`racahZTerm_swap_cols_12`) | `V^2 <= 0` or `bool`/`NaN`/`inf` (`ValueError`); full Racah $6j$ orthogonality / Biedenharn-Elliott pentagon identity and analytic $j^{-5/2}$ error bound unproved |
| **Exact Quantum Presheaf & $U(3)$** (`domain/presheaf/`, `holonomy.py`, `speculative/quantum_presheaf.py`) | Zero-float `BasicMatrix[GaussianRational]` causal presheaf with unbounded `1 << max(1, past)` dimension, $\mathbb{Q}$-rank $\check{H}^1$, unitary decoherence $\operatorname{Tr}(K_\beta \rho K_\alpha^\dagger)$, and forward 9-DOF Haar $U(3)$ loop product | Finite acyclic posets; Hermitian PSD trace-1 $\rho$ (`speculative/` uses float64/complex128 `numpy`); Born rule postulated | `try_overlap_compatibility`, `try_cech_h1_dimension`, `decoherence.py:296-343`, `holonomy.py:151-195` | Hasse-compatible states with marginal trace distance $1$ (`evaluate_overlap_compatibility`); `born_rule_derived=False`; non-Born Sorkin $I_3 \neq 0$ |
| **Null-Cone Area-Clock, $106/45$, UV, AdS & Schur** (`null_cone/8_proofs.lean`, `scripts/gram_audit.py`) | Discrete weighted Cauchy-Schwarz, conditional $A \propto \ell^2$, cleared-denominator `106/45` & `x^2=257/347`, finite-carrier `spectral_markov_rank_bound`, `L1` product factorization, `Fin d -> Int` Schur orthogonal residual | Finite `Nat`/`Int`/`Fraction` carriers and PSD Gram matrices; classical Schwarzschild saddle `(5.66)` | `8_proofs.lean:74-1023` (`18` audited main theorems); `gram_audit.py` on `records/gram_example.json` | `[P_clock, P_Q] != 0`, non-uniform `f_N(L) = N/(L+N)`, paired zero vs negative AdS subrows, partial-sample Schur bias, and continuum `O1`–`O6` obligations |
| **Hex Wall, Gauge/SM Exclusion & Speculative Controls** (`alpha_wall.py`, `l1_sm_susy_proximity.py`, `speculative/*.py`) | Planar $\{3,6\}$ interior sum $6+18R$ vs boundary turning sum $2\pi$; zero 3-2-1 matches in 10-group catalog; explicit round-trip flags for $(c,\hbar,G)$ and RGE fits | Planar equilateral tiling; 10/20-group finite menus; `default_si_comparison_is_round_trip=True` | `high_energy.py`, `l1_sm_susy_proximity.py`, `speculative/test_speculative_physics.py` (`12/12`) | Regular 3D/4D simplices do not tile $\mathbb{R}^3/\mathbb{R}^4$; `independently_determines_si_constants=False`; `h, G, alpha, gamma_BI, v, Lambda` not derived |

### 1.2 KWIK — Know What It Knows (Verified Finite Results Across 5 Directories)

#### A. Lean 4 Formalizations (`experiments/general_relativity/lean4/` & `null_cone/8_proofs.lean`)

Toolchain: `leanprover/lean4:v4.33.0`, zero external dependencies (zero `Mathlib`, zero `Std`).

- **`lean4/` (`GR002` package, `24` `.lean` files):** `lake env lean GR002/AxiomAudit.lean` (`467` lines) checks **`420`** declarations across all **`16`** `GR002.*` modules with **`0`** `sorryAx` and only Core Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Module (`lean4/GR002/`) | Lines / Audited | Theorems & Verified Scope (Finite / Exact Carrier) |
| --- | --- | --- |
| `ExactRat.lean` | `1292` / `185` | Ordered-field arithmetic and `iabs`/`qabs` lemmas over `ExactRat.Q` (`qabs_zero`, `qabs_of_nonneg`, `qabs_of_nonpos`, `int_sq_nonneg`, `int_eq_of_pos_mul_eq`, etc.). |
| `QuotientL1Duality.lean` | `345` / `20` | Arbitrary `(m n : Nat)` over `ExactRat.Q`: `weak_lp_duality`, `quotient_inf_ge_dual_pairing`, `gauge_pairing_invariant`, `isRepairInf_gauge_invariant`, `zero_gap_optimality_sufficient`, `complementary_slackness_implies_zero_gap`, weighted `List E` counterparts, `concrete_rational_dual_witness`. |
| `SimplicialComplex.lean` | `542` / `54` | Arbitrary finite face-closed complexes `FC V`, `dd` ($\partial^2 = 0$), `delta_sq` ($\delta^2 = 0$), quotient `H1 K`, decidable `deltaDec`, `ring3_h1_nontrivial` vs `tri3_h1_trivial`. |
| `HodgeComplexGeneral.lean` | `177` / `21` | Arbitrary `(m n k : Nat)` exact-rational matrix Laplacians `lap0`/`lap1`/`lap2` (`lap1_symmetric`, `quadForm_lap1_decomp`, `quadForm_lap1_nonneg`, `hodge_kernel_iff_harmonic`, `hodge_intertwining`). |
| `HodgeSplitC3.lean` | `187` / `9` | Upgraded from basis points to global `hodge_split_global_l1_bound`, `hodge_split_global_ratio_le` ($\le 7/3$ on `Rat^3 \ {0}`), and `hodge_split_global_supremum_attained`. |
| `HodgeDiracSUSY.lean` | `55` / `3` | `d1_d0_nilpotent`, `delta1_is_3_identity`, `delta0_is_3_minus_sum` on `Rat^3` (`K_3` triangle linear algebra only). |
| `PonzanoRegge6j.lean` | `511` / `40` | `racah_111_111_prefactor_sq_and_sum` (`1/6`), `roberts_exterior_plus_interior_eq_pi_sum`, `roberts_exterior_ne_interior_when_nonorthogonal`, 2-step Schläfli variation (`discrete_path_action_bound_two_step`, `coordinate_monotone_two_step_eq_endpoint`, `nonmonotone_path_variation_exceeds_endpoint`), general integer `AdmissibleTriad`/`Admissible6j`/`triadDeltaSq`/`racahZTerm` + `S_4` symmetries. |
| `LinearEnergy.lean` | `140` / `13` | `norm_scal_homogeneity`, `linear_energy_scaling`, unique zero at `t = 0` for $\lvert t \rvert \Phi$ ($\Phi > 0$). |
| `ReggeDeficit.lean` | `107` / `11` | `hex_disk_interior_deficit_vanishes`, `hex_disk_total_turning_eq_two_pi`, `rhombus_wall_turning_eq_two_pi`, `naive_2pi_boundary_artifact_units_formula` ($24 + 18(R-1) = 6 + 18R$), `naive_minus_turning_spurious_excess`. |
| `TopDimensionVanishing.lean` | `43` / `3` | `cochain_dim_zero_above_top`, `dim_3_cochains_vanish_on_2_complex`, `complex_simplices_empty_above_top`. |
| `RestrictionContractivity.lean` | `344` / `11` | `isRepairInf_of_isRepairMin`, `sumOver_map_le_of_nonneg`, finite restriction contractivity over `ExactRat.Q`. |
| `LossCocycle.lean` | `104` / `5` | `loss_cocycle_additivity`, `cochain_map_contractive_transport`, `coarseSum2_contractive`, `coarse_loss_cocycle_witness`. |
| `LorentzNormObstruction.lean` | `416` / `17` | `basis3_signature_2_1`, `N3_witness_properties`, `B3_conjugates_N3_to_two_N3`, `basis4_signature_3_1`, `N4_witness_properties` (boost/signature obstruction to entrywise $L^1$ invariance). |
| `NonlinearL1Bound.lean` | `196` / `11` | `dotVec_le_l1Norm_of_linf_le_one`, `conditional_nonlinear_l1_lower_bound_of_ball_rem` (ball remainder lower bound). |
| `GramSchurCompleteness.lean` | `629` / `14` | Finite rational Gram Schur complement completeness and non-negativity identities (`sumFin_id_left`, etc.). |
| `PhaseClosureCounterexample.lean` | `148` / `3` | `fixed_rational_turn_phase_closure_counterexample` (`(1,1,1)` at $2\pi/3$), `unit_turn_phase_closure_iff_dvd`, `interval_phase_closure_implies_zero_charge`. |

- **`algebraic_quantization_of_gravity_from_the_null_cone/8_proofs.lean` (`1044` lines):** Compiles directly via `lean 8_proofs.lean` (exit `0`, `0` `sorryAx`), auditing **`18`** main `NullConeAudit.*` theorems (`L1027-1044`) across **`60`** total `theorem` declarations:
  - Area-clock & boost: `weighted_cauchy_schwarz` (`L74`), `cauchy_schwarz_area_clock_bound` (`L112`), `cycle_variance_bound_and_sign_obstruction` (`L156`).
  - Sen `106/45` & Footnote 23: `sen_log_coefficient_and_fn23_consistency` (`L140`).
  - UV modes & spectral Markov: `angularMultSum_closed` (`L201`), `zero_point_angular_sum_diverges` (`L215`), `second_arg_invariant_pred_unbounded_and_penalty_bound` (`L234`), `two_cutoff_mode_cost_bounds` (`L260`), `infinite_mean_finite_cutoff_mass` (`L276`), `bessel_orth_ineq` (`L555`), `spectral_markov_rank_bound` (`L645`), `spectral_markov_rank_bound_le` (`L795`).
  - Rank-1 projector & disjoint cut: `given_rank_one_projector_sandwich` (`L814`), `rank_one_projector_idempotent_of_unit` (`L826`), `nat_prefix_sum_unbounded_iff_neg_mul_unbounded_below` (`L842`), `disjoint_product_l1_sum_factorizes` (`L900`), `disjoint_cut_paired_zero_vs_neg_subset` (`L917`).
  - Schur Gram completeness: `int_additive_defect_vanishes_iff_zero` (`L928`), `gram_orthogonal_residual_iff_in_span` (`L943`), `gram_example_schur_witness` (`L1009`).

#### B. Remediated & Disciplined Core in `src/gr_l1/`

Modules operating cleanly within their declared finite carrier hypotheses and explicit non-claims (`AuthorityEffect: None`):

- **Exact finite solvers (`domain/solvers/`):** `exact_lp.py:89-99, 125-163, 324-493` rejects `bool`/non-finite floats via `_to_fraction`, bounds simplex pivot loops (`max_iterations`), and emits `Result[ExactL1Result, DomainError]`; `evidence.py:147-170` enforces witness validation in `SolverResult.try_new_certified`; `finite_obstruction.py:196-260` classifies cochains with SHA-256 bindings and dual period witnesses; `hodge_primal_dual.py:146-206` retires all 8 stubs behind `_deprecated_heuristic_refusal()` (`Err(..., refusal=True)`); `network_simplex/boundary.py:107-140` computes integer min-cost flow for $\Phi_1$.
- **Exact quantum presheaf & $U(3)$ holonomy:** `domain/presheaf/{basic_matrix,causal_set,density,density_matrix,quantum_presheaf,decoherence}.py` contains zero float/complex/numpy/scipy/cmath imports or literals (enforced by `test_presheaf_package_contains_zero_float_or_numpy_imports_and_literals`); `quantum_presheaf.py:170-177, 282-324, 534-555` removes the $2^3$ cap (`1 << max(1, past)`), checks shared-past marginal compatibility (`try_overlap_compatibility`), computes $\mathbb{Q}$-rank `try_cech_h1_dimension`, and propagates `Err` in `try_coboundary_norm`; `decoherence.py:296-428` computes exact $\operatorname{Tr}(K(\beta)\rho_{\mathrm{init}} K(\alpha)^\dagger)$ over `BasicMatrix[GaussianRational]` while flagging `born_rule_postulated=True, born_rule_derived=False`; `domain/cochain/holonomy.py:151-217` restores forward `t12_p @ t23_p @ t31_p` multiplication (`L195`), samples 9-DOF Haar $U(3)$ via Ginibre QR (`_random_u3`), and tags `alpha_provenance_note="external_arc_average_not_derived"`.
- **Regge, 6j, Schläfli & WdW (`domain/regge/`, `application/regge/`):** `ponzano_regge_6j.py:58-181` adds `wigner_6j_float` with `bool` guard alongside exact `wigner_6j_exact`; `ponzano_regge.py:66-149, 151-225, 246-340` adds `evaluate_ponzano_regge_asymptotic`, `evaluate_roberts_exterior_convention`, `evaluate_schlafli_path_bound` inside $V^2 > 0$, plus M4 `_validate_real_seq` (`L115-134`) rejecting `bool`/`NaN`/`inf` (`test_ponzano_regge_rejects_bool_and_nonfinite_inputs` at `test_regge_deficit_and_6j.py:165-209`); `l1_regge.py:968-1049, 1117-1194` converts fixed-valency checks into explicit 0-DOF tables (`evaluate_fixed_3d_valency_table`, `evaluate_fixed_4d_valency_table`) and adds `solve_rational_affine_l1_ball_step`; `wdw_constraint.py:32-44, 79-115, 445-773` fixes `(min, max)` edge lookup, `1 / dual_volume` scalar curvature (`L110`), `compute_barycentric_dual_volumes`, `(1,5)` `dewitt_supermetric_tetrahedron`, `evaluate_dirac_bracket_residual`, `evaluate_coupled_wdw_system`, and `solve_exact_wdw_quotient_checked`.
- **Pipelines, fences, quarantine & Rust receipt bridge:** `higgs_certificate.py:46-189` and `l1_topological_defects.py:93-150, 212-343` call live `solve_exact_l1_quotient_checked`, drop fabricated `lean4_proof_witness` strings, and set `is_pure_topological_derivation=False`, `is_dark_energy_derived=False`; `entrypoints/run_notebook.py:31-123` uses `nbclient`/`nbformat` with ROP `Result`; `entrypoints/claim_vs_reality_plots.py:21-25, 109, 178-184, 239` narrows `Mapping` types cleanly (`mypy` `0` errors); `infrastructure/rust_bridge/regge_4d_receipt.py:129-250, 381-461` enforces exact `type(v) is bool/int/str` guards, `closed_s4`, `refinement`, `holonomy_identity`, and `Fraction(1, 576)` Cayley-Menger parity; `infrastructure/legacy_quarantine/*.py` enforce `is_valid=False` and `authority_effect="None"` fail-closed.

#### C. Repaired Speculative Suite (`experiments/general_relativity/speculative/`)

All 6 historical monoliths (originally 26,433 lines) have been decomposed into 9 ROP Python modules + `speculative/llm.txt` (`12/12` `pytest`, `mypy --strict` `0`, `ruff` `0`):

- `core.py`: `_exact_typed_equal` array-safe `Ok`/`Err`, `guard_int`/`guard_finite_float`/`guard_nonnegative_float`/`guard_positive_float`, and 3-state `LandauReceipt` (`PASS | FAIL | NOT_RUN`).
- `dimensional_reduction.py`: overflow/underflow-safe scaling flagging default SI values via `default_si_comparison_is_round_trip=True`, `independently_determines_si_constants=False`.
- `quantum_presheaf.py` (`1241` lines): float64/complex128 `DensityMatrix` validation, axis-permuted `partial_trace_qubits`, `initial_factors`-bound `DecoherenceFunctional`, `CechCohomology` unassigned-edge `Err` propagation, `evaluate_overlap_compatibility` counterexample, and `sorkin_status="NOT_RUN"` guard (`born_rule_postulated=True, born_rule_derived=False`).
- `l1_defect_combinatorics.py` (`810` lines), `spectral_rg_stability.py`, `transport_holonomy_tiling.py`, `gauge_selection_rge.py`, `__init__.py`, `test_speculative_physics.py`: midpoint `d_out` fix, exact integer Laurent $\sum_k N_k^2$ cross-checked against `Fraction`, Cholesky PSD warning on non-orthogonal eigenvectors, $C_5$ TV vs cluster-carrier $L^\infty$ state discrepancy (`0.25`), Taylor $1 - \operatorname{sinc}(h)^2$, full $U(3)$ matrix covariance $\|W'_{\text{fwd}} - V_1 W_{\text{fwd}} V_1^\dagger\|_F$, and explicit $\alpha_i \le 0.5$ / `signal_lower_bound` separation.

#### D. Null-Cone Dissection Bundle (`experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/`)

Contains `28` files (`12` root: `1_README.md`, `2_dag.json` [`6` goals, `26` claims, `8` withdrawn], `3_paper.pdf` [83 pp., SHA-256 `d17caccbee57cfbee6fc2eeed2e5a53467c9401be979fd2952aa2bf92d5443af`], `3_paper.md`, `4_replies.md`, `5_dissection.{md,pdf}`, `6_review_for_the_authors.md`, `7_paper_rewritten.md`, `7_paper_rewritten_checks.py`, `8_checks.py`, `8_proofs.lean`; `13` files in `records/`; `3` scripts in `scripts/`). Verified passing artifacts: `lean 8_proofs.lean` (`0` exit, `18` audited main theorems, `0` `sorryAx`), `8_checks.py` (`26/26` claims, `6/6` goals, `12/12` selftest traps, exit `0`), `7_paper_rewritten_checks.py` (`32/32`, exit `0`), `scripts/gram_audit.py records/gram_example.json` (`0` exit, matching `gram_example_schur_witness`), `3_paper.pdf` & `5_dissection.{md,pdf}` SHA-256 custody, and `records/claim_dag_validation_receipt.json` (`3/3` negative controls `true`).

### 1.3 Hardcoded / Imported Physical Constants & Structural Assumptions

| Imported Constant / Assumption | Source Locations (Worktree) | Current Treatment & Epistemic Status |
| --- | --- | --- |
| `l_P`, `t_P`, `m_P`, `c = l/t`, `hbar = m*l*c`, `G = (l/m)*c^2` | `speculative/dimensional_reduction.py` | **Repaired:** explicit `default_si_comparison_is_round_trip=True`, `independently_determines_si_constants=False` (retires old `h` `5.3e4x` / `G` `1.4e-54x` false claims) |
| `QED_ALPHA_INV = 137.035999177`, `4*pi^3 + pi^2 + pi` | `src/gr_l1/domain/regge/alpha_wall.py:12,30-32`, `walk.py:156` | Explicitly tagged NIST 2022 reference (`is_qed_theorem: False`, `formula_selected_post_hoc: True`) |
| `ALPHA_EM_INV_MZ = 127.9`, `alpha_s(M_Z) = 0.118`, `M_GUT`, `M_SUSY`, `M_Z`, `v = 246`, SM/MSSM $\beta$-coeffs | `speculative/gauge_selection_rge.py`, `src/gr_l1/application/pipelines/pure_diagnostics.py:83-90` | **Separated:** `gauge_selection_rge.py` separates conditional 20-group filter & $\alpha_i \le 0.5$ perturbativity from microcausality; `pure_diagnostics.py:89` falls back to `natural_scale = 1.0` when unscaled |
| `immirzi_gamma = 0.274066` | `src/gr_l1/domain/regge/monte_carlo.py:211`, `application/regge/l1_regge.py:78,1009-1035`, `domain/fences/barbero_immirzi.py:12`, `cosmological_ads.py:12` | Imported LQG black-hole entropy parameter; `l1_regge.py` isolates optional `ExternalBarberoImmirzi` ansatz diagnostic from classical action |
| `d = 4`, signature `(-,+,+,+)` / ambient $\mathbb{R}^{1,3}, \mathbb{R}^3$ | `src/gr_l1/domain/regge/lorentzian_regge.py:114-277`, `cauchy_sandwich.py:75`, `bianchi.py:15-53` | **Undischarged:** ambient $\mathbb{R}^{1,3}$ / $\mathbb{R}^3$ coordinate containers and `eta = [-1,1,1,1]` remain un-derived |
| `x^2 = 257/347` (Sen `106/45`), `Z_beta < infinity` | `null_cone/7_paper_rewritten.md`, `8_proofs.lean:140,842`, `3_paper.md` (p.47) | Pinning conflict in `3_paper.md` p.47 (`l(D)/r_h` free vs fn. 23 pinned `x`); `Z_beta < infinity` assumed as an unproved term in disjoint-cut `(5.44)` |

### 1.4 Failures, Circularities & Repairs (Discharged vs Partially Discharged vs Undischarged)

#### A. `experiments/general_relativity/speculative/` — **DISCHARGED**

- All 6 historical monoliths (including the `10,643`/`10,649`-line duplicate pair, `03_bounty_602_dimensional_reduction.py`, `gut_l1_derivation.py`, `Constraint-Based Selection...py`, and old `quantum_presheaf.py`) have been decomposed and repaired into 9 strict-typed modules (`core.py`, `dimensional_reduction.py`, `quantum_presheaf.py`, `l1_defect_combinatorics.py`, `spectral_rg_stability.py`, `transport_holonomy_tiling.py`, `gauge_selection_rge.py`, `__init__.py`, `test_speculative_physics.py`) + `speculative/llm.txt`.
- Verified: `pytest speculative/test_speculative_physics.py` (`12/12`), `mypy --strict speculative` (`0` errors across `9` files), `ruff check speculative` (`0` errors).
- Remaining bounded scope note: `speculative/quantum_presheaf.py` intentionally operates on float64/complex128 `numpy` matrices (unlike `src/gr_l1/domain/presheaf/`'s exact `Fraction`/`GaussianRational`) and stays decoupled from `exact_lp.py` (`speculative/llm.txt:5,34`).

#### B. `experiments/general_relativity/src/gr_l1/` — **MIXED (Discharged vs Partially Discharged vs Undischarged)**

##### 1. Discharged in `src/gr_l1/`

- `domain/solvers/exact_lp.py:89-99, 125-163, 324-493`: `bool`/non-finite guards (`_to_fraction`), bounded simplex pivots (`max_iterations`), `Err(DomainError)` instead of `OverflowError`/`RuntimeError` (`test_omc_08_exact_lp_rejects_nonfinite_and_bounds_iterations`).
- `domain/solvers/evidence.py:147-170` & `hodge_primal_dual.py:146-206` & `finite_obstruction.py:196-260`: `try_new_certified` checks convergence/witness/gap; 8 `NotImplementedError` stubs retired behind `_deprecated_heuristic_refusal()`; `AssertionError` replaced by `RuntimeError` (`test_deprecated_solver_returns_fail_closed_refusal`).
- `domain/presheaf/` (`basic_matrix.py`, `causal_set.py`, `density.py`, `density_matrix.py`, `quantum_presheaf.py:170-177,282-324,534-555`, `decoherence.py:296-428`): zero-float `GaussianRational` carrier, unbounded `1 << max(1, past)` local Hilbert dim, `try_overlap_compatibility`, $\mathbb{Q}$-rank `try_cech_h1_dimension`, propagated `Err`, and $\operatorname{Tr}(K(\beta)\rho K(\alpha)^\dagger)$ (`test_presheaf_unbounded_past_noncontiguous_trace_overlap_and_cech_h1`, `test_quantum_presheaf_sorkin_i3_live_initial_state_and_refusals`).
- `domain/cochain/holonomy.py:151-217`: forward `t12_p @ t23_p @ t31_p` (`L195`), 9-DOF Haar $U(3)$ Ginibre QR (`_random_u3`), and `alpha_provenance_note` (`test_omc_06_u3_gauge_invariance_nonscalar_diagonal_link`).
- `domain/regge/ponzano_regge_6j.py:126-181` & `ponzano_regge.py:66-149, 151-225, 246-340`: `wigner_6j_float`, Roberts exterior asymptotics, $V^2 > 0$ Schläfli variation, and M4 `_validate_real_seq` `bool`/finiteness guards (`test_wigner_6j_float_half_integer_and_asymptotic_roberts_convention`, `test_schlafli_cone_and_geometric_varying_angles`, `test_ponzano_regge_rejects_bool_and_nonfinite_inputs`).
- `domain/fences/barbero_immirzi.py:73` & `domain/geometry/simplex.py:144-162, 259-268`: `k` clamped into `[k_min, k_max]` (no `KeyError: 6`) and `bool` guard on edge lengths.
- `application/fences/l1_topological_defects.py:93-150, 212-343` & `application/pipelines/higgs_certificate.py:46-189` & `entrypoints/run_notebook.py:31-123` & `entrypoints/claim_vs_reality_plots.py:21-25,109,178-184,239`: live `solve_exact_l1_quotient_checked` calls, stripped `lean4_proof_witness`, honest `is_dark_energy_derived=False`, `nbclient` notebook runner, and `mypy`-clean `_as_mapping` narrowing (`test_omc_01_c3_hodge_split_inflation_and_signed_regge_action`, `test_omc_04_higgs_certificate_live_cochain_coupling`, `test_pr591_round3_finding4_notebook_missing_kernel_and_trivial_execution`).
- `application/ddc/cascade_solver.py:95, 113-117, 167-208` & `engine.py:76-85, 121-129, 303`: `_sync_network` keeps `CascadeSolver.network` and `ddc_engine.network` synchronized; `DDCStepCert.is_valid` checks scalars & `_VALID_DDC_MOVES`; `step_ddc` rejects unknown `move_type` (`test_omc_02_hollow_3cycle_attach_normal_cell_syncs_ddc_engine`).
- `application/solvers/dual_witness.py:95-165` & `phi_l1_lp.py:144-149` & `infrastructure/legacy_quarantine/*.py`: strict caller `tol`, removed `DivergenceFreeDual` silent bypass, fail-closed `BaseSolver.verify_output` (`authority_effect="None"`).

##### 2. Partially Discharged in `src/gr_l1/`

- `application/regge/l1_regge.py:825-904, 968-1049, 1117-1194`: `A_eq=I` converted to explicit 0-DOF valency tables + exact `solve_rational_affine_l1_ball_step`, **but** `solve_regge_l1_step` (`L825-904`) still computes a float64 finite-difference Jacobian + SciPy `linprog`.
- `application/regge/wdw_constraint.py:32-115, 116-295, 445-773`: coupled `evaluate_coupled_wdw_system`, `(1,5)` `dewitt_supermetric_tetrahedron`, and `evaluate_dirac_bracket_residual` added, **but** legacy `build_hamiltonian_scalar_constraint` / `solve_joint_wdw_constraints` (`L116-305`) remain and `_accumulate_tet_divergence` (`L587-605`, line `602`) assigns synthetic modulo axes `dir_vec[(b - a) % 3] = 1.0 / length`.
- `domain/regge/monte_carlo.py:207-409`: `equilibrium_certified=False`, `model_scope="uncoupled_1site_k_in_3_to_8_not_4d_simplicial_mc"` added, **but** physics remains an uncoupled 1-site `k in {3..8}` sampler rather than 4D simplicial Monte Carlo.
- `application/ddc/router.py:14-37, 56-78`, `growth_iterator.py:66-147`, `application/solvers/network_lp.py:91-312`, `phi_l1_lp.py:74-185`: `StopIteration` on `{}` fixed in `network_lp.py:267-273` and `steps=step+1` fixed in `growth_iterator.py:129`, **but** `_phi1_exact_matrix`, `_solve_l1_lp`, `solve_phi` still run float64 SciPy `linprog` and `raise` exceptions; `router.py:56` skips post-init `d1 @ d0 == 0` re-check; `growth_iterator.py:101` midpoint subdivision still cannot lower graph 0-cochain $\ell^1$ norm.
- `infrastructure/rust_bridge/regge_4d_receipt.py:129-250, 381-461`: exact `Fraction(1, 576)` & strict JSON type guards added, **but** still reads static `fixtures/regge_4d_receipt.json` without executing live Rust / PyO3 FFI.

##### 3. Undischarged in `src/gr_l1/`

- `domain/regge/{lorentzian_regge,cauchy_sandwich,bianchi}.py`: retain global ambient $\mathbb{R}^{1,3}$ / $\mathbb{R}^3$ coordinates, scalar `d_2 omega_R`, and injected `(0.5, -0.25)` cochain constants; `49` E2E tests in `code/tests/e2e/` fail on missing F4/F5/F6 symbols (`freudenthal_bianchi`, `ordered_dual_cell_bianchi_word`, `exact_metric_returns`, `spin_lift_test`, `lorentz_norm`, `gram_audit`, `relative_extension`, `kasner`, `rhombus_wall`, `five_triangle_fan_descent`).
- `application/pipelines/pure_diagnostics.py:89`: `natural_scale = 1.0` fallback when `scaled_masses_gev is None`; `code/higgs_pure_linear_certificate.json` checked-in file lacks the 4 new M3 live-evaluation keys.
- `domain/ports.py:19-26`: `ExactQuotientPort` uses `-> Any` and has `0` implementers; `pyproject.toml:70-76` omits `sympy` from `domain` forbidden modules (`presentation.py:13` imports `sympy`).

#### C. `null_cone/`, `lean4/`, and `code/` — Newly Discovered & Remediated Defects

1. **`null_cone/8_checks.py` — REMEDIATED (`algebraic_quantization_of_gravity_from_the_null_cone/8_checks.py:237-682`, `algebraic_quantization_of_gravity_from_the_null_cone/8_checks.py:1090-1204`):** Implemented all `8` missing `2_dag.json` checks (`uv_angular_multiplicity_and_spectral_mass`, `uv_cutoff_heuristic_and_nonuniform_limit`, `spectral_markov_and_projector_lemmas`, `bounded_area_trace_iff_finite_dim`, `disjoint_factorization_and_2p_identity`, `horizon_residue_integral_and_wick`, `gram_schur_finite_completeness_lemma`, `second_variation_and_kernel_vs_commutator`), expanded `selftest` to `12` traps, and added `--emit-receipt` (`26/26` claims, `6/6` goals, `12/12` selftest traps pass, exit `0`).
2. **`null_cone/7_paper_rewritten_checks.py` — REMEDIATED (`algebraic_quantization_of_gravity_from_the_null_cone/7_paper_rewritten_checks.py:135-145`):** `run_checks` now evaluates the `P7` alternating geometric derivative series via positive symbol `r_pole` (`sp.summation` then substitution `exp(-a_pos)`) and passes `32/32` checks (exit `0`).
3. **`null_cone/records/` & `scripts/build_records.py` — REMEDIATED (`algebraic_quantization_of_gravity_from_the_null_cone/scripts/build_records.py:34-115`):** `is_valid_execution_receipt` and `build_typed_payload` now gate supported claim-review emission on `records/check_execution_receipt.json` (emitting `0` supported / `26` unreviewed when absent) and populate dependency edges; regenerated `typed_claim_reviews.json` (`26/26` supported, `0` stale), `claim_dag.json`, and `claim_dag_validation_receipt.json` (SHA-256 prefix 0cc618c79ff8).
4. **`code/tests/e2e/` & `REGGE_WALK.md` — OPEN:** `49` missing F4/F5/F6 Python API surfaces, `test_e2e_null_cone_bundle.py:184-191` (expecting removed `sources/` PDF) plus `cargo run ... validate_claim_dag` `120.0s` timeouts without prebuilt binary, `test_e2e_tier3_cross_feature.py:251` (`18` vs `26` claims), and `test_f1_t2_ledger_to_file_links_resolve` (`5` broken Rust links in `REGGE_WALK.md`).

### 1.5 KWIO — Know What It Owes Mathematics and Physics (All 5 Directories)

1. **Lean 4 Mathematical Obligations (`lean4/`):** Still owes (i) **strong LP duality existence** (Farkas/Motzkin/simplex termination) in `QuotientL1Duality.lean`; (ii) finite-dimensional **rank-nullity / Betti** and subdivision-invariance theorems in `SimplicialComplex.lean`; (iii) binding `d0`/`d1` to `FC V` incidence matrices and proving **orthogonal Hodge direct-sum existence** $C^1 = \mathrm{im}\, d_0 \oplus \ker \Delta_1 \oplus \mathrm{im}\, d_1^*$ in `HodgeComplexGeneral.lean`; (iv) general $C_n$ split bound beyond $C_3$ in `HodgeSplitC3.lean`; and (v) full **Racah $6j$ orthogonality / Biedenharn-Elliott pentagon identity** and large-$j$ asymptotic remainder bounds in `PonzanoRegge6j.lean`.
2. **Intrinsic Simplicial Geometry & Non-Abelian Holonomy (`src/gr_l1/domain/regge/`):** Still owes intrinsic edge-length / Cayley-Menger Lorentzian geometry (`lorentzian_regge.py`, `cauchy_sandwich.py`, `bianchi.py` free of ambient $\mathbb{R}^{1,3}/\mathbb{R}^3$ containers), framed non-abelian $SO(3)/SO(3,1)$ dual-cell Bianchi products $\prod_h T_h U_h^{\sigma_h} T_h^{-1} = I$ (and the missing `freudenthal_bianchi`, `lorentz_norm`, `gram_audit`, `relative_extension`, `kasner`, `rhombus_wall`, `five_triangle_fan_descent` E2E modules), and coupled 4D simplicial Monte Carlo.
3. **Presheaf, Dual-Witness & Exact LP Integration (`src/gr_l1/`, `speculative/`):** Still owes `ExactQuotientPort` wiring into `router.py`, `network_lp.py`, `phi_l1_lp.py`, and `l1_regge.py` (replacing float64 LP/FD steps), unified `CascadeAggregate`, exact `Fraction`/`GaussianRational` global joint-state feasibility LPs for `evaluate_overlap_compatibility`, and replacement of `_accumulate_tet_divergence:602` synthetic modulo axes.
4. **Ab-Initio Physics, Quantum Foundations & Continuum Limits:** Still owes ab-initio derivations of $(c,\hbar,G,\alpha,\gamma_{\mathrm{BI}},v,M_{\mathrm{SUSY}},M_{\mathrm{GUT}},\Lambda)$ (all currently imported or circular round trips), Born-rule derivation beyond postulation (`decoherence.py`), SM chiral anomaly / $N_g=3$ selection, genuine 4D Lorentzian Regge EoMs + Dirac bracket closure under refinement, and triangulation-refinement convergence bounds.
5. **Observer-Indexed $\langle E, \rho \rangle_O$ Quarantine & Null-Cone `O1`–`O6`:** `null_cone/` still owes `O1` (concrete unitary rep of `(4.2d)–(4.2e)` & pure-extension $\omega$ tracking fn. 20), `O2` (closed limiting clock operator $\widehat{\bar{u}}_*$ on $\mathcal{H}_\omega$ & uniform `(L,K)` resolvent beyond fn. 18), `O3` (joint `[P_clock, P_Q] != 0` bound & boost-cut commutativity without assuming `Tr(e^{-s}) < infinity` as an unproved term), `O4` (AdS `Z_beta < infinity` without circular `(5.44)`), `O5` + Schur (dynamic $\Delta_{\mathrm{BU}}$ beyond finite PSD Gram samples & Lorentzian `(5.71)` derivation), `O6` (renormalized `(6.13)` tensor Hadamard subtraction + `S(ker E^(1)) <= ker E^(1)`), Sen p.47 `l(D)/r_h` vs fn. 23 `x = sqrt(257/347)` reconciliation, and explicit $\langle E, \rho \rangle_O$ / `AuthorityEffect: None` framing in `7_paper_rewritten.md` and `1_README.md`.

### 1.6 M1/M2 Opponent API Dispatch Outcome (`debates_manifest.json`)

Verified against `C:\Users\a343o\.gemini\antigravity\scratch\teamwork_tmp\debates\debates_manifest.json` (`updated_at_utc: 2026-11-27T07:35:30Z`, `AuthorityEffect: None`) and all `48` `<issue_id>.json` receipts:

- **Aggregate Outcome (`48` issues = `16` M1 [`1.5-Math-1..4`, `1.5-Phys-1..4`, `1.3-1..8`] + `13` `1.4A` [`1.4A-1a..4`] + `19` `1.4B` [`1.4B-Regge-1..7`, `Presheaf-1..3`, `Holonomy-1`, `Fence-1..3`, `Pipeline-1`, `DDA-1..4`]):** **`0 SETTLED` / `0 UNSETTLED` / `48 API_FAILED`**.
- **Sakana `fugu-ultra-v2.0` (`https://api.sakana.ai/v1/responses`, `effort: xhigh`, `stream: true`, `background: false`):** Returned HTTP `429` (`usage_limit_reached`: `"Subscription weekly limit is exhausted. ... Try again after 2026-11-30T00:00:00+00:00"`, `resets_at: 1795996800`) on all **`4`** live Round-1 probe calls (`1.5-Math-1`, `1.3-1`, `1.4A-1a`, `1.4B-Regge-1`). The remaining **`44`** issues (`14` M1 + `30` M2) were circuit-broken (`rounds_executed: 0`, `rounds: []`).
- **OpenAI `gpt-6.2-astra` (`https://api.openai.com/v1/responses`, `effort: xhigh`, `background: true`):** Completed all **`4`** live Round-1 probes with `parse_error: null` and `verdict: "PROPOSE"`:
  1. `1.5-Math-1` (`resp_08a61527b586c37c006b08f9ebf99887d2a4a0ed5c160e08db`, `435.06s`): proposed `KWIO15` (`FC V` ranked simplex complex, `dd`, `delta_sq`, Čech $H^1$) + `Fraction` Fourier-Motzkin solver.
  2. `1.3-1` (`resp_02a4088f385a1c14006b08fe85df3c87d28418973e01a4c680`, `261.00s`): proposed `ScalingAudit` `[L,M,T]` determinant `2` & `(c, s*hbar, G/s)` non-identifiability witness.
  3. `1.4A-1a` (`resp_004326834b9a442c006b092fd0876487d2b636509660bef015`, `311.74s`): proposed `ScaleAudit` `three_not_fit` & `scaling_core.py` dimension-tuple propagation catching `h*c` at `c=1`.
  4. `1.4B-Regge-1` (`resp_086eb75a768b450c006b093111803c87d2883b2be5897d3670`, `417.81s`): proposed `ReggeTable` + `lift_ball` exact rational affine $\ell^1$ ball reduction.
- **Why None Dual-Settled:** Fugu HTTP `429` blocked Round 1 opposing replies and Rounds 2–3 convergence on every probe, and Astra's draft Lean proposals imported `Std`/`Lean` rather than zero-dependency Core Lean 4 (`v4.33.0`). M3 independently adapted the pure Core `FC V` complex (`GR002/SimplicialComplex.lean`) and rational affine ball step (`l1_regge.py`).

---

## Part II — `/techne-code-python-principal-developer`: Architecture, Engineering, Rust Parity & Extensions

### 2.1 Contract, Architecture, ROP & Parity Status (Post-M3/M4)

1. **Anemic Dicts & Missing Wire DTOs (`RULE_DDD_PROFESSIONAL_STANDARDS_001`):**
   - **Remediated in part:** `regge_4d_receipt.py:129-250, 381-461` now enforces exact `type(v) is bool/int/str` checks (rejecting `"false"` / `True` coercions) and `Fraction(1, 576)` parity; `claim_vs_reality_plots.py:21-25` narrows `diag` via `_as_mapping`.
   - **Still open:** `98` functions have top-level `dict[...]` / `Dict[...]` returns (`107` total return annotations referencing `dict`/`Dict`, `228` public `Any` occurrences across `97` files / `1016` functions in `src/gr_l1/`), and `0` Pydantic v2 DTOs exist.
2. **Clean Architecture & Aggregate Boundaries (`RULE_CLEAN_ARCH_INWARD_001`):**
   - **Remediated in part:** `domain/fences/__init__.py` exists; `hodge_primal_dual.py:146-206` retired its 8 `NotImplementedError` stubs; `CascadeSolver._sync_network` (`cascade_solver.py:113-117, 167-208`) synchronizes `ddc_engine.network`; `dual_witness.py` and `degree2_dual_witness.py` share `_dual_witness_core.py`.
   - **Still open:** `domain/ports.py:19-26` (`ExactQuotientPort`) still returns `-> Any` with `0` implementers (`TraceSink` is implemented by `DDCTraceRecorder.emit` at `trace_recorder.py:100`); `pyproject.toml:70-76` omits `sympy` from `domain` forbidden modules (`domain/cochain/presentation.py:13` imports `sympy`); `importlinter` is not installed (`exit 1`); `CascadeSolver` and `DDCEngine` still do not share a single `CascadeAggregate`.
3. **ROP Convergence & Failure Paths (`RULE_ROP_RESULT_MONAD_001`):**
   - **Remediated in part:** `Result`-returning functions increased to `168` (`0` `assert` in `src/`); `exact_lp.py`, `evidence.py`, `finite_obstruction.py`, `domain/presheaf/`, `l1_regge.py` (new functions), and `entrypoints/run_notebook.py` (`nbclient` replacing raw `exec()`) convert key failure paths to `Result` or explicit errors.
   - **Still open:** `294` `raise` statements remain (`application/solvers/network_lp.py`, `phi_l1_lp.py`, `application/ddc/router.py`, `l1_regge.py:825-904` float64 FD+LP); `trace_recorder.py:125` uses wall-clock `time.time()` with no injectable clock and keeps `_global_recorder` (`L156`).
4. **Rust PROD Parity & FFI Seam (`RULE_FFI_RESULT_PARITY_001`):**
   - `code/rust/sciences/physics/relativity/general_relativity/` holds `48` `.rs` files (`omega_general_relativity` crate, `exact_regge/`, `bin/regge_4d.rs`, `fixtures/regge_4d_receipt.json`) with `0` PyO3 / `cdylib` exports; `regge_4d_receipt.py` still validates a static JSON fixture rather than invoking a live Rust binary or PyO3 FFI boundary.
5. **Packaging, Entrypoints & Artifact Hygiene:**
   - **Remediated:** `pyproject.toml:10-15` now declares `numpy`, `scipy`, `sympy`, plus `[plots]`, `[notebooks]`, `[dev]`; `code/README.md` & `code/run_notebook.ps1` match `gr_l1.entrypoints.run_notebook`; `speculative/` monoliths decomposed with `speculative/llm.txt`; `experiments/general_relativity/llm.txt` updated for `30` test suites / `390` unit tests / `16` audited `GR002.*` modules; `null_cone/8_checks.py` (`26/26` claims, `6/6` goals, `12/12` selftest traps), `7_paper_rewritten_checks.py` (`32/32`), and `null_cone/records/` receipts pass.
   - **Still open:** `code/higgs_pure_linear_certificate.json:1-29` is stale against `compute_higgs_certificate_data()`; `REGGE_WALK.md` has `5` broken relative links into retired `code/rust/src/...`; `infrastructure/legacy_quarantine/*.py` omit `QUARANTINED_HISTORICAL = True`; under `OMC-GR-2026-11-27-15`, `code/tests/e2e/test_e2e_null_cone_bundle.py:184-191` (expecting removed `sources/` PDF) and `code/tests/e2e/test_e2e_tier3_cross_feature.py:251` (expecting `18` vs `26` claims) remain unaligned.

### 2.2 Priority Engineering & Math Roadmap

| Priority | Improvement / Extension | Concrete Engineering & Math Action |
| --- | --- | --- |
| **P0** | **Align `code/tests/e2e/` `null_cone` expectations & `REGGE_WALK.md` links** | `null_cone/` (`8_checks.py`, `7_paper_rewritten_checks.py`, `scripts/build_records.py`, `records/`) is repaired; remaining P0 gaps are aligning `test_e2e_null_cone_bundle.py:184-191` (`sources/`), updating `test_e2e_tier3_cross_feature.py:251` (`26` claims), and fixing the `5` Rust links in `REGGE_WALK.md`. |
| **P0** | **Implement missing F4/F5/F6 physics modules & clean `higgs` receipt** | Deliver intrinsic `freudenthal_bianchi`, `ordered_dual_cell_bianchi_word`, `exact_metric_returns`, `spin_lift_test`, `lorentz_norm`, `gram_audit`, `relative_extension`, `kasner`, `rhombus_wall`, `five_triangle_fan_descent` (`49` E2E failures); regenerate `code/higgs_pure_linear_certificate.json`. |
| **P0** | **Wire `ExactQuotientPort` & replace `wdw` modulo axes** | Implement `ExactQuotientPort` in `exact_lp.py`; migrate `router.py`, `network_lp.py`, `phi_l1_lp.py`, and `l1_regge.py:825-904` off float64 LP/FD; replace `_accumulate_tet_divergence:602` synthetic `(b - a) % 3` axes with 3-metric / Cayley-Menger edge unit vectors; remove `pure_diagnostics.py:89` `1.0` fallback. |
| **P1** | **Add Pydantic v2 DTOs, `CascadeAggregate` & live Rust FFI** | Add strict Pydantic v2 DTOs at `regge_4d_receipt.py` & `trace_recorder.py` (with injectable clock), unify `CascadeSolver`/`DDCEngine` into `CascadeAggregate`, and build a PyO3 or live `cargo run --bin regge_4d` bridge. |
| **P2** | **Enforce packaging/quarantine & Lean 4 extensions** | Install `import-linter`, ban `sympy` in `domain` (`pyproject.toml:70-76`), add `QUARANTINED_HISTORICAL = True` in `legacy_quarantine/*.py`, and advance Lean 4 (`QuotientL1Duality` strong LP duality, `HodgeComplexGeneral` direct sum, `PonzanoRegge6j` Racah orthogonality). |

### 2.3 Principal-Developer `EvidenceReceipt` Summary

```text
authority_effect:      "None"
sys_executable:        py -3.12 (win32)
worktree_branch_base:  feat/gr-math-phys-review off 5add6bb4b (+ M3 & M4 edits)
gates_passed_m4:       ruff(src,code/tests,speculative)=0, mypy(domain+app+plots, 84 files)=0,
                       mypy(--strict speculative, 9 files)=0, pytest_unit=390/390,
                       pytest_speculative=12/12, pytest_e2e_lean4=13/13,
                       lake_build=0 (31 jobs), AxiomAudit=0 (420 decls, 0 sorryAx),
                       lean_8_proofs=0 (18 audited main thms, 0 sorryAx), gram_audit=0,
                       null_cone_8_checks=0 (26/26 claims, 6/6 goals, 12/12 selftest traps),
                       null_cone_7_rewritten_checks=0 (32/32), validate_claim_dag=0
gates_failed_m4:       pytest_e2e_unfiltered=78/137 (59 failed at M4 baseline; null_cone/ now fixed),
                       importlinter=1 (not installed)
open_obligations:      [missing_e2e_physics_modules, code_tests_e2e_sources_and_t3_09_alignment,
                       stale_higgs_json, float64_lp_and_wdw_modulo_axes, zero_pydantic_dtos,
                       no_live_rust_ffi, lean4_strong_duality_and_racah_orthogonality,
                       m1_m2_fugu_429_unsettled]
```

### 2.4 Unfiltered `code/tests/e2e/` Failure Breakdown (`78 passed, 59 failed` / `137` total)

| E2E Suite File | Passed | Failed | Total | Verified Root Causes |
| --- | ---: | ---: | ---: | --- |
| `test_e2e_gr_lean4.py` | `13` | `0` | `13` | All pass (`leanprover/lean4:v4.33.0`, `0` `sorryAx`, Core axioms). |
| `test_e2e_prose_and_ledgers.py` | `19` | `1` | `20` | `test_f1_t2_ledger_to_file_links_resolve` fails on `5` broken `../../code/rust/src/{quantum_physics,omega_general_relativity}/...` links in `REGGE_WALK.md`. |
| `test_e2e_nonlinear_and_dual.py` | `13` | `1` | `14` | Missing `five_triangle_fan_descent` / `fan_descent_fixture` / `check_fan_descent`. |
| `test_e2e_bianchi_returns_lorentz.py` | `2` | `12` | `14` | Missing `freudenthal_bianchi`, `ordered_dual_cell_bianchi_word`, `exact_metric_returns`, `compare_metric_return_reversal`, `spin_lift_test`, `lorentz_norm`. |
| `test_e2e_gram_relative_kasner_wall.py` | `0` | `22` | `22` | Missing `gram_audit.gram_residual` (`9`), `relative_extension` (`6`), `kasner.curved_vacuum_test` (`2`), `alpha_wall` (`5`: `rhombus_wall`, `phase_closure_counterexample`, `refinement_diagnostic`). |
| `test_e2e_null_cone_bundle.py` | `12` | `8` | `20` | M4 baseline had `8` failures; M5 T1 fixed `8_checks.py` (`26/26` + `12` selftest traps), `7_paper_rewritten_checks.py` (`32/32`), and `records/` (`validate_claim_dag.exe` passes); `sources/` PDF expectation (`L184-191`) & `cargo run` `120.0s` timeouts without prebuilt binary remain open in `code/tests/e2e/`. |
| `test_e2e_tier3_cross_feature.py` | `5` | `11` | `16` | `10` missing F5/F6 symbols (`t3_02..05, 08, 11, 12, 14..16`); `1` `t3_09` DAG claim count mismatch (`26` in `2_dag.json` & `typed_claim_reviews.json` vs `18` expected at `L251`). |
| `test_e2e_tier4_workflows.py` | `4` | `4` | `8` | `t4_w2, w3, w4` missing F5/F6 symbols (`t4_w5` underlying `8_checks.py --selftest` now passes `12/12`); `t4_w1, w6, w7, w8` pass at M4 baseline. |

---

## Part III — `/omega-old-man-red-team`: Adversarial Audit (`AuditFindingV1`)

### 3.1 Dual-Witness & Seven Science Gates Snapshot

- **Exact rational dual-certified modules:** `domain/solvers/exact_lp.py`, `domain/solvers/finite_obstruction.py`, `domain/solvers/network_simplex/boundary.py`, `application/solvers/dual_witness.py` & `degree2_dual_witness.py` (via `_dual_witness_core.py`, strict caller `tol` enforced), `application/fences/l1_topological_defects.py`, `application/pipelines/higgs_certificate.py`, and `application/regge/l1_regge.py:1117-1194` (`solve_rational_affine_l1_ball_step`).
- **Remaining float64 LP paths:** `application/ddc/router.py:14-37, 80-83` (`_phi1_exact_matrix`), `application/solvers/network_lp.py:125-139`, `application/solvers/phi_l1_lp.py:74-185` (now enforces `DivergenceFreeDual.try_create` at `L144-149`), `application/solvers/degree_generic_residual.py`, and `application/regge/l1_regge.py:825-904` (FD Jacobian + SciPy `linprog`).

### 3.2 `AuditFindingV1` Records (`OMC-GR-2026-11-26-01..14` + `OMC-GR-2026-11-27-15..20`)

```yaml
- finding_id: "OMC-GR-2026-11-26-01"
  status: "DISCHARGED"
  gate: "claim_to_code_parity"
  severity: "BLOCKER"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/fences/l1_topological_defects.py:93-150"
    - "experiments/general_relativity/src/gr_l1/application/fences/l1_topological_defects.py:212-343"
  resolution: "evaluate_c3_hodge_split_inflation computes live solve_exact_l1_quotient_checked; fabricated lean4_proof_witness removed; is_pure_topological_derivation=False and is_dark_energy_derived=False enforced. Verified by test_fermion_and_cosmological_constant_derivations.py and test_l1_topological_defects_exactness_and_no_scipy_ast."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-02"
  status: "DISCHARGED"
  gate: "algorithmic_state_integrity"
  severity: "BLOCKER"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/ddc/cascade_solver.py:113-117"
    - "experiments/general_relativity/src/gr_l1/application/ddc/cascade_solver.py:167-208"
  resolution: "CascadeSolver._sync_network binds self.network and self.ddc_engine.network together on attach_normal_cell (note: shared CascadeAggregate wrapper still recommended). Verified by test_omc_02_hollow_3cycle_attach_normal_cell_syncs_ddc_engine and test_pr591_finding1_cell_attachment_syncs_ddc_engine_network."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-03"
  status: "DISCHARGED"
  gate: "dual_witness_certification"
  severity: "BLOCKER"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/solvers/_dual_witness_core.py"
    - "experiments/general_relativity/src/gr_l1/application/solvers/dual_witness.py:95-165"
    - "experiments/general_relativity/src/gr_l1/application/solvers/degree2_dual_witness.py:15-166"
  resolution: "Shared _dual_witness_core.py enforces caller tol strictly without 1e-7 relaxation or tautological res_ok (degree2_dual_witness.py kept as thin wrapper). Verified by test_omc_03_dual_certified_solver_strict_tol_failure and test_dual_certificate_float_nan_inf_and_strict_tol_guards."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-04"
  status: "PARTIALLY DISCHARGED"
  gate: "synthetic_curve_detection"
  severity: "MAJOR"
  blocking: true
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/pipelines/higgs_certificate.py:46-189"
    - "experiments/general_relativity/src/gr_l1/entrypoints/claim_vs_reality_plots.py:21-25,109,178-184,239"
    - "experiments/general_relativity/src/gr_l1/application/pipelines/pure_diagnostics.py:89"
    - "experiments/general_relativity/code/higgs_pure_linear_certificate.json:1-29"
  resolution: "higgs_certificate.py now calls live solve_exact_l1_quotient_checked over rational grids and claim_vs_reality_plots.py passes mypy (0 errors via _as_mapping). Remaining defects tracked in OMC-GR-2026-11-27-18 (stale JSON artifact) and OMC-GR-2026-11-27-20 (natural_scale=1.0 fallback)."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-05"
  status: "DISCHARGED"
  gate: "fail_closed_attestation"
  severity: "BLOCKER"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/infrastructure/legacy_quarantine/solver.py:178-203"
    - "experiments/general_relativity/src/gr_l1/infrastructure/legacy_quarantine/regge_susy_saturation_solver.py"
  resolution: "BaseSolver.verify_output recomputes SHA-256 witness digests fail-closed, requires status=='SOLVED', and emits authority_effect='None'. Verified by test_omc_05_quarantine_verifier_fail_closed and test_all_five_quarantine_receipts_present_and_falsified (QUARANTINED_HISTORICAL module constant remains a minor gap)."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-06"
  status: "DISCHARGED"
  gate: "dimensional_and_mathematical_soundness"
  severity: "BLOCKER"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/speculative/dimensional_reduction.py"
    - "experiments/general_relativity/speculative/transport_holonomy_tiling.py"
    - "experiments/general_relativity/src/gr_l1/domain/cochain/holonomy.py:151-217"
  resolution: "speculative/ monoliths decomposed into 9 ROP modules (12/12 pytest, mypy --strict 0, ruff 0) with explicit round-trip flags; holonomy.py fixes forward t12_p @ t23_p @ t31_p product and 9-DOF Haar U(3) Ginibre QR sampler. Verified by test_omc_06_u3_gauge_invariance_nonscalar_diagonal_link."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-07"
  status: "PARTIALLY DISCHARGED"
  gate: "carrier_and_type_hygiene"
  severity: "MAJOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/infrastructure/rust_bridge/regge_4d_receipt.py:129-250,381-461"
    - "code/rust/sciences/physics/relativity/general_relativity/fixtures/regge_4d_receipt.json"
  resolution: "Strict type(v) is bool/int/str guards, closed_s4/refinement/holonomy_identity checks, and exact Fraction(1, 576) parity discharged (test_pr591_finding5_receipt_rejects_coercions_and_violated_invariants). Live Rust binary / PyO3 FFI execution and Pydantic v2 DTOs remain open."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-08"
  status: "DISCHARGED"
  gate: "exact_vs_float_and_rop_totality"
  severity: "MAJOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/domain/solvers/exact_lp.py:89-163,324-493"
  resolution: "_to_fraction rejects bool/nan/inf and _exact_l1_simplex_q bounds pivots via max_iterations returning Err(DomainError). Verified by test_omc_08_exact_lp_rejects_nonfinite_and_bounds_iterations and test_exact_lp_checked_refusals_negative_controls."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-09"
  status: "PARTIALLY DISCHARGED"
  gate: "silent_failure_and_validation_bypass"
  severity: "MAJOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/domain/presheaf/quantum_presheaf.py:170-177,282-324,534-555"
    - "experiments/general_relativity/src/gr_l1/domain/presheaf/decoherence.py:296-428"
    - "experiments/general_relativity/src/gr_l1/application/solvers/phi_l1_lp.py:144-149"
    - "experiments/general_relativity/src/gr_l1/application/solvers/network_lp.py:91-312"
  resolution: "presheaf/ and decoherence.py fixed in exact GaussianRational arithmetic and phi_l1_lp.py enforces DivergenceFreeDual.try_create; network_lp.py:267-273 fixes empty StopIteration. Remaining gap: network_lp._solve_l1_lp and phi_l1_lp.solve_phi still use float64 SciPy linprog and raise."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-10"
  status: "PARTIALLY DISCHARGED"
  gate: "adm_and_lp_model_fidelity"
  severity: "MAJOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/regge/l1_regge.py:825-1194"
    - "experiments/general_relativity/src/gr_l1/application/regge/wdw_constraint.py:32-115,445-773"
    - "experiments/general_relativity/src/gr_l1/domain/regge/monte_carlo.py:207-409"
    - "experiments/general_relativity/src/gr_l1/domain/regge/ponzano_regge.py:66-340"
  resolution: "ponzano_regge bool/finite/Schlafli fixes (with M4 _validate_real_seq + test_ponzano_regge_rejects_bool_and_nonfinite_inputs), 0-DOF valency tables + solve_rational_affine_l1_ball_step, coupled WdW system, and honest monte_carlo scope flags discharged. Remaining: l1_regge float64 FD+LP (L825-904), uncoupled 1-site MC, legacy WdW proxy, and synthetic modulo axes in OMC-GR-2026-11-27-19."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-11"
  status: "PARTIALLY DISCHARGED"
  gate: "dda_and_boundary_invariants"
  severity: "MAJOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/ddc/engine.py:76-129,303"
    - "experiments/general_relativity/src/gr_l1/application/ddc/growth_iterator.py:66-147"
    - "experiments/general_relativity/src/gr_l1/application/ddc/router.py:14-83"
  resolution: "step_ddc rejects unknown move_type, DDCStepCert.is_valid checks scalars & moves, and growth_iterator.py:129 tracks steps_executed = step + 1. Remaining: router._phi1_exact_matrix uses float64 linprog, router.py:56 omits post-init d1 @ d0 == 0 re-check, and midpoint subdivision leaves graph L1 norm invariant."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-12"
  status: "PARTIALLY DISCHARGED"
  gate: "packaging_and_entrypoint_hygiene"
  severity: "MAJOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/pyproject.toml:10-85"
    - "experiments/general_relativity/src/gr_l1/entrypoints/run_notebook.py:31-123"
    - "experiments/general_relativity/src/gr_l1/domain/fences/barbero_immirzi.py:60-97"
    - "experiments/general_relativity/code/run_notebook.ps1:1-35"
  resolution: "pyproject.toml declares scipy/sympy/extras; run_notebook.py uses nbclient/nbformat with ROP Result; barbero_immirzi.py:73 clamps k_range; code/README.md & run_notebook.ps1 align; old speculative monoliths decomposed. Remaining: importlinter not installed and sympy not in domain forbidden_modules (pyproject.toml:70-76)."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-13"
  status: "PARTIALLY DISCHARGED"
  gate: "lean4_vs_python_parity"
  severity: "MINOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/lean4/GR002/AxiomAudit.lean:1-467"
    - "experiments/general_relativity/llm.txt:91-105"
    - "experiments/general_relativity/src/gr_l1/domain/fences/l1_sm_susy_proximity.py:190-200"
    - "experiments/general_relativity/src/gr_l1/domain/fences/hodge_dirac_susy.py:86-145"
  resolution: "GR002 expanded to 420 audited declarations across 16 modules (QuotientL1Duality, SimplicialComplex, HodgeComplexGeneral, global HodgeSplitC3, S_4 PonzanoRegge6j); llm.txt §5 & AxiomAudit.lean header synced in M4. Remaining: strong LP duality existence, Hodge direct-sum existence, Racah orthogonality, and hollow vs filled C_3 parity."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-26-14"
  status: "DISCHARGED"
  gate: "evidence_builder_and_trace_custody"
  severity: "MINOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/domain/solvers/evidence.py:147-170"
    - "experiments/general_relativity/src/gr_l1/domain/solvers/finite_obstruction.py:196-260"
    - "experiments/general_relativity/src/gr_l1/domain/solvers/hodge_primal_dual.py:146-206"
    - "experiments/general_relativity/src/gr_l1/infrastructure/trace_recorder.py:24-158"
  resolution: "try_new_certified enforces witness checks, finite_obstruction removes AssertionError, hodge_primal_dual retires stubs, and DDCTraceRecorder implements TraceSink.emit with _atomic_write_json (injectable clock for time.time() at L125 remains minor)."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-27-15"
  status: "PARTIALLY DISCHARGED"
  gate: "null_cone_bundle_parity_and_custody"
  severity: "BLOCKER"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/8_checks.py:237-682"
    - "experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/8_checks.py:1090-1204"
    - "experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/7_paper_rewritten_checks.py:135-145"
    - "experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/2_dag.json:85-409"
    - "experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/scripts/build_records.py:34-115"
    - "experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/records/check_execution_receipt.json"
    - "experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/records/typed_claim_reviews.json"
    - "experiments/general_relativity/algebraic_quantization_of_gravity_from_the_null_cone/records/claim_dag_validation_receipt.json"
    - "experiments/general_relativity/code/tests/e2e/test_e2e_null_cone_bundle.py:184-191"
  resolution: "Implemented C7a..C13a checks, --emit-receipt, and 12 selftest traps in 8_checks.py (26/26 claims, 6/6 goals, 12/12 selftest traps, exit 0); evaluated P7 via r_pole in 7_paper_rewritten_checks.py (32/32, exit 0); gated build_records.py on check_execution_receipt.json and refreshed typed_claim_reviews.json (26 claims/reviews), claim_dag.json, and claim_dag_validation_receipt.json (0cc618c79ff8). Remaining open in code/tests/e2e/: test_e2e_null_cone_bundle.py:184-191 expects removed sources/ PDF and test_e2e_tier3_cross_feature.py:251 expects 18 claims."
  required_repair: "Align test_e2e_null_cone_bundle.py:184-191 with pinned 3_paper.pdf and update test_e2e_tier3_cross_feature.py:251 to 26 claims."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-27-16"
  status: "OPEN"
  gate: "e2e_surface_implementation_parity"
  severity: "BLOCKER"
  blocking: true
  evidence_refs:
    - "experiments/general_relativity/code/tests/e2e/test_e2e_bianchi_returns_lorentz.py"
    - "experiments/general_relativity/code/tests/e2e/test_e2e_gram_relative_kasner_wall.py"
    - "experiments/general_relativity/code/tests/e2e/test_e2e_nonlinear_and_dual.py"
    - "experiments/general_relativity/code/tests/e2e/test_e2e_tier3_cross_feature.py"
    - "experiments/general_relativity/code/tests/e2e/test_e2e_tier4_workflows.py"
  counterexample: "49 E2E tests fail because expected F4/F5/F6 modules/functions (freudenthal_bianchi, ordered_dual_cell_bianchi_word, exact_metric_returns, spin_lift_test, lorentz_norm, gram_audit, relative_extension, kasner, rhombus_wall, five_triangle_fan_descent) do not exist in src/gr_l1/, alongside 3 cargo run 120s timeouts."
  reproducer: "py -3.12 -m pytest code/tests/e2e -m 'not f2 and not f3' -q"
  required_repair: "Implement the intrinsic F4/F5/F6 physics modules in src/gr_l1/ (per Seq 2, 4, 6, 8) and ensure bounded offline Rust validation."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-27-17"
  status: "OPEN"
  gate: "ledger_link_integrity"
  severity: "MAJOR"
  blocking: true
  evidence_refs:
    - "experiments/general_relativity/REGGE_WALK.md"
    - "experiments/general_relativity/code/tests/e2e/test_e2e_prose_and_ledgers.py:464-480"
  counterexample: "test_f1_t2_ledger_to_file_links_resolve fails on 5 relative links in REGGE_WALK.md targeting ../../../code/rust/src/{quantum_physics,omega_general_relativity}/... instead of ../../../code/rust/sciences/physics/..."
  reproducer: "py -3.12 -m pytest code/tests/e2e/test_e2e_prose_and_ledgers.py -k test_f1_t2_ledger_to_file_links_resolve"
  required_repair: "Update the 5 relative Rust links in REGGE_WALK.md to point to existing paths under code/rust/sciences/physics/."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-27-18"
  status: "OPEN"
  gate: "generated_artifact_custody"
  severity: "MAJOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/code/higgs_pure_linear_certificate.json:1-29"
    - "experiments/general_relativity/src/gr_l1/application/pipelines/higgs_certificate.py:113-173"
  counterexample: "Checked-in code/higgs_pure_linear_certificate.json lacks exact_unit_quotient, live_quotient_evaluated, ray_classification, and ray_grid_basis produced by compute_higgs_certificate_data()."
  reproducer: "Compare json.loads(Path('code/higgs_pure_linear_certificate.json').read_text()).keys() against compute_higgs_certificate_data().keys()."
  required_repair: "Regenerate code/higgs_pure_linear_certificate.json from compute_higgs_certificate_data()."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-27-19"
  status: "OPEN"
  gate: "simplicial_geometry_fidelity"
  severity: "MAJOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/regge/wdw_constraint.py:116-305"
    - "experiments/general_relativity/src/gr_l1/application/regge/wdw_constraint.py:587-605"
  counterexample: "_accumulate_tet_divergence at L602 assigns synthetic coordinate axes dir_vec[(b - a) % 3] = 1.0 / length independent of tetrahedron 3-metric geometry, while legacy build_hamiltonian_scalar_constraint / solve_joint_wdw_constraints remain uncoupled."
  reproducer: "Inspect wdw_constraint.py:587-605; permute vertex labels (0,1,2,3) and observe non-covariant axis assignment."
  required_repair: "Compute edge unit vectors from intrinsic 3-metric / Cayley-Menger Cholesky embedding of each tetrahedron and retire or fence legacy diagonal_kinetic_proxy_uncoupled_h_perp paths."
  authority_effect: "None"

- finding_id: "OMC-GR-2026-11-27-20"
  status: "OPEN"
  gate: "synthetic_scale_fallback"
  severity: "MINOR"
  blocking: false
  evidence_refs:
    - "experiments/general_relativity/src/gr_l1/application/pipelines/pure_diagnostics.py:85-90"
  counterexample: "run_ewsb_pure_diagnostic overwrites natural_scale = 1.0 at L89 whenever lggr_unscaled['scaled_masses_gev'] is None, ignoring computed phi_l1_primitive_difference."
  reproducer: "Inspect pure_diagnostics.py:85-90."
  required_repair: "Propagate computed dimensionless primitive difference or explicit None/unscaled status instead of hardcoded 1.0."
  authority_effect: "None"
```

---

## Part IV — `/code-review`: Two-Axis Standards & Spec Status (Post-M3/M4)

### Standards Status

- **Discharged Hard Violations:** Caller-minted validity in `legacy_quarantine/solver.py:178-203` & `engine.py:76-129`; fabricated archive filenames (old monoliths decomposed into `speculative/` with `speculative/llm.txt`); `bool` guards in `simplex.py:144-162, 259-268`, `cascade_solver.py:95`, `ponzano_regge.py:115-134`, `regge_4d_receipt.py`; raw `exec()` in `run_notebook.py` (`nbclient` ROP runner); `pyproject.toml:10` missing dependencies (`scipy`/`sympy` declared); `claim_vs_reality_plots.py` `mypy` errors (`0`).
- **Remaining Standard & Smell Gaps:** `pyproject.toml:70-76` omits `sympy` from `domain` forbidden modules (`presentation.py:13` imports `sympy`) and `importlinter` is not installed; `0` Pydantic v2 DTOs (`98` top-level `dict`/`Dict` returns, `228` public `Any` occurrences, `294` `raise` statements); `domain/ports.py:19-26` (`ExactQuotientPort`) has `0` implementers and returns `-> Any`; `trace_recorder.py:125,156` keeps `time.time()` and `_global_recorder`; `legacy_quarantine/*.py` omit `QUARANTINED_HISTORICAL = True`; `CascadeSolver` and `DDCEngine` still lack a unified `CascadeAggregate`.

### Spec Status (`gr_py_refactor.md` & `TEST_INFRA.md` F8–F10)

- **Delivered:** `speculative/` decomposition (`9` modules + `speculative/llm.txt`); `domain/fences/__init__.py`; `GR002` Lean 4 expansion (`420` audited declarations, `0` `sorryAx`); `TraceSink.emit` implemented on `DDCTraceRecorder`; `390/390` unit + `12/12` speculative + `13/13` Lean E2E passing; `null_cone/8_checks.py` (`26/26` claims, `6/6` goals, `12/12` selftest traps) + `7_paper_rewritten_checks.py` (`32/32`) + `records/` (`check_execution_receipt.json`, `typed_claim_reviews.json`, `claim_dag_validation_receipt.json`) passing.
- **Remaining Spec & E2E Gaps:** PyO3 Rust bridge (`omega_general_relativity` under `code/rust/sciences/physics/relativity/general_relativity/` has `0` FFI exports); `code/tests/e2e/` missing F4/F5/F6 Python APIs (`49`), `sources/` PDF conflict (`test_e2e_null_cone_bundle.py:184-191`), `t3_09` `26 != 18` claim count (`test_e2e_tier3_cross_feature.py:251`), and `REGGE_WALK.md` broken Rust links; `code/higgs_pure_linear_certificate.json` stale keys; `48/48` `API_FAILED` opponent debates due to Sakana HTTP `429`.

---

## Part V — Claim Hygiene Summary (Unified `OMC-GR-*` IDs)

1. **What this review supports:** Verified file/line evidence and executed command results across all `5` directories (`algebraic_quantization_of_gravity_from_the_null_cone/`, `code/`, `src/gr_l1/`, `speculative/`, `lean4/`) confirming that M3/M4/M5-T1 discharged `OMC-GR-2026-11-26-01, 02, 03, 05, 06, 08, 14` (and partially discharged `04, 07, 09, 10, 11, 12, 13` plus `OMC-GR-2026-11-27-15`), `ruff` (`0`), `mypy` (`84` + `9` files `0`), `pytest` unit (`390/390`), `speculative` (`12/12`), `test_e2e_gr_lean4.py` (`13/13`), `GR002/AxiomAudit.lean` (`420` declarations, `0` `sorryAx`), `null_cone/8_proofs.lean` (`18` audited main theorems, `0` `sorryAx`), `null_cone/8_checks.py` (`26/26` claims, `6/6` goals, `12/12` selftest traps), and `null_cone/7_paper_rewritten_checks.py` (`32/32`), while recording `OMC-GR-2026-11-27-16..20` and the exact `48/48` `API_FAILED` outcome in `debates_manifest.json`.
2. **What this review does not support:** Does not support any settled M1/M2 opponent agreement (`0 SETTLED`, Sakana HTTP `429` until `2026-11-30T00:00:00+00:00`), does not support passing status for `code/tests/e2e/` unfiltered (`59/137` failed at M4 baseline; `test_e2e_null_cone_bundle.py:184-191` `sources/` PDF conflict and `test_e2e_tier3_cross_feature.py:251` `18`-claim expectation remain open), does not execute live Rust `cargo test` in `code/rust/sciences/physics/relativity/general_relativity/`, and does not derive continuum GR, SM, GUT, Born rule, or ab-initio physical constants.
3. **Narrowest defensible claim:** On `feat/gr-math-phys-review` (`5add6bb4b` + M3/M4/M5-T1 repairs) with `AuthorityEffect: None`, Core Lean 4 finite identities/complexes (`GR002` `420` declarations; `null_cone/8_proofs.lean` `18` audited main theorems), `null_cone/` executable checks (`8_checks.py` `26/26` + `12` selftest traps; `7_paper_rewritten_checks.py` `32/32`), standalone exact-rational primal-dual solvers (`exact_lp.py`, `finite_obstruction.py`, `domain/presheaf/`), and decomposed speculative negative controls (`speculative/`) hold within their declared finite carriers and explicit round-trip flags, whereas `OMC-GR-2026-11-27-16..20`, `code/tests/e2e/` alignment on `OMC-GR-2026-11-27-15`, partial float64 LP/modulo-axis paths (`09..12`), Lean strong-duality/Hodge-decomposition/Racah-orthogonality gaps (`13`), and missing F4/F5/F6 physics modules remain open.
4. **Next test / action needed:** Remediate `OMC-GR-2026-11-27-16..20` (`REGGE_WALK.md` Rust links, `code/higgs_pure_linear_certificate.json`, `wdw_constraint.py:602` intrinsic edge vectors, `pure_diagnostics.py:89`), align `test_e2e_null_cone_bundle.py:184-191` and `test_e2e_tier3_cross_feature.py:251`, execute the `10` progressive opponent sequences in `experiments/general_relativity/progressive_prompt_sequences.md` once Sakana `fugu-ultra-v2.0` quota resets (`2026-11-30T00:00:00+00:00`), and re-run `code/tests/e2e/` alongside `e2e_suite/` M5 acceptance checks.
