# Source-First Triage Register for GR Physics Integration (2026-11-28)

**AuthorityEffect:** None.

**Target Research Program:** `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/` (GR-002 / Chalmers-to-Regge / Null-Cone / Presheaf & Duality)

**Integration Branch / Worktree:** `feat/gr-physics-integration-2026-11-28` (branched from `origin/main` `a32f21cbe0aaa85cac3c776878ae75093d5aef25`)

**Companion Full File Inventory (Main Checkout Temp File):** `code/rust/physics_inventory/gr_source_inventory_2026-11-28.md` (733 files across 11 source paths)

If the temporary inventory is unavailable, reconstruct it from the pinned Git
revision with `python atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/scripts/generate_gr_source_inventory.py`
at the repository root. The generator checks the per-path counts and sizes
below and writes the file hashes without overwriting an existing inventory.
A shallow checkout needs the integration base commit recorded below.

## 0. Source Provenance & Exact Git Revisions

Every source file across all 11 requested paths was verified byte-identical (`git diff --name-only` = 0 files changed) across all inspected revisions:

| Reference | Exact Revision | Relationship / Notes |
|---|---|---|
| Survey 1 Scan Revision (`feat/omega-codex-eschaton-seed`) | `27f89173efe4a2d98ce0ec48a618f0800595de30` | Read-only source revision recorded at initial survey |
| Current `feat/omega-codex-eschaton-seed` `HEAD` | `8dec7679185cd62ac7cf206b71db0e05825f9079` | Zero diff across all 11 paths vs `main` and `origin/main` |
| Local `main` | `d7fe5050d3b2cd8465ce808c4bf46515c9532276` | Ancestor of `origin/main` (`6` commits behind, `0` unpushed) |
| `origin/main` (Integration Base) | `a32f21cbe0aaa85cac3c776878ae75093d5aef25` | Current upstream base for `feat/gr-physics-integration-2026-11-28` |
| `feat/gr-review-2026-11-26` (PR #605) | `9d630d6a681bf7d024054f9ef8f19a07413e89a4` | Merged ancestor of `main` (`33` commits behind `main`; `merge-base = 9d630d6a6`) |

**Prior Integration Check (`experiments/general_relativity/`):**
- Of the 11 requested paths, **only** `code/rust/sciences/physics` had partial prior references (`REGGE_WALK.md:59-60`, `src/gr_l1/infrastructure/rust_bridge/regge_4d_receipt.py:253-271`, `code/tests/e2e/conftest.py:462-489`, specifically the `candidates` fixture tuple at `464-483`).
- All 10 remaining paths (`atlas/archive/quantum_like_files/code`, `dag/derivations/24_dressing_field`, `dag/derivations/12_black_holes`, and the 7 `lean4/*.lean` files) had **zero** references in `experiments/general_relativity/`.
- Deleted artifacts `experiments/general_relativity/archive/` and `experiments/general_relativity/GR_review_and_experiments_2026-11-26.zip` remain absent.

---

## 1. Overview Across All 11 Requested Source Paths

| # | Source Path | Files | Bytes | Triage Disposition | Target Integration Slice |
|---:|---|---:|---:|---|---|
| 1 | `atlas/archive/quantum_like_files/code` | 21 | 491,933 | **Mixed:** 3 Direct, 5 Indirect/Comparison, 13 Out-of-Scope | M4 (`nonabelian_dfm`, `holonomy_bridge` ledger, Class III(b) boost Gram) |
| 2 | `dag/derivations/24_dressing_field` | 2 | 65,200 | **Direct (§3.9, §3.2) + Indirect (§3.5, §3.8)** with **2026-10-21 errata** & open `TFQ-1137` | M2, M3, M4 (Cartan-Regge & Borel DFM under scoped terms) |
| 3 | `dag/derivations/12_black_holes` | 7 | 54,744 | **Direct (`DER-12800`/`12802`) + Indirect (`DER-12801`)** | M2 (`HorizonReportFibre.lean`), M4 (report-fibre Python + HaPPY control doc) |
| 4 | `fm/lean/Studies/RaveraDfmFiniteToContinuum.lean` | 1 | 16,436 | **Mixed:** Direct (3 boost-plane Cartan-Regge + `Mat2Rat` triangle) / Out-of-Scope (EW, CKM, anomalies) | M2 (`RaveraDfmCartanRegge.lean`, respecting 2026-10-21 errata) |
| 5 | `fm/lean/Math/LinearAlgebra/RaveraDfmTree.lean` | 1 | 3,897 | **Direct** (constructive-`Q` `Mat2Rat` triangle tree-chord factorization) | M2 (`RaveraDfmCartanRegge.lean`) |
| 6 | `fm/lean/Math/MathematicalPhysics/ReggeFiniteAction.lean` | 1 | 2,235 | **Direct** (finite Regge sum + `zero_action_does_not_imply_flat`; uses Mathlib, needs `GR002.ExactRat` port) | M2 (`GR002/ReggeFiniteAction.lean`) |
| 7 | `fm/lean/Studies/ReggeWdwCore.lean` | 1 | 19,071 | **Out-of-Scope / Quarantined** (false/vacuous `Prop` definitions and tautologies) | Quarantined (do not import) |
| 8 | `fm/lean/Math/MathematicalPhysics/WittenPairing.lean` | 1 | 1,927 | **Indirect / Comparison-Map** (formal weighted spectral pairing; zero index != empty ground sector) | M2 (`GR002/WittenSpectralPairing.lean`) |
| 9 | `fm/lean/Studies/WorldLGGRWitness.lean` | 1 | 9,386 | **Direct** (Local-Green / Global-Red non-factorization dichotomy) | M2 (`ObserverRefinementAndLGGR.lean`), M4 |
| 10 | `fm/lean/Studies/WorldObserverDirectedColimitNoGo.lean` | 1 | 21,722 | **Direct** (observer refinement variance, reverse quotient factor, `n^2` budget, `ghost_unrealized`, `ScopeFence`) | M2 (`ObserverRefinementAndLGGR.lean`), M4 |
| 11 | `code/rust/sciences/physics` | 696 | 9,509,140 | **Mixed:** Tier A/B Direct (`omega_general_relativity`, `tfqm_ravera_dfm`, `spin_structure_obstruction`, `lorentz_boost`), Tier C Indirect, Tier D & non-GR crates Out-of-Scope/Quarantined | M3 (live Rust bridges & parity checks) |

---

## 2. Directly Useful Sources (Mathematical/Engineering Role & Terms)

### 2.1 Exact 4D Regge Geometry, Hinge Transport & Holonomy (`code/rust/sciences/physics`)
- **Paths:**
  - `code/rust/sciences/physics/relativity/general_relativity/exact_regge/` (10 files, `#![forbid(unsafe_code)]`: `mod.rs`, `manifold.rs`, `action.rs`, `simplicity.rs`, `closure.rs`, `connection.rs`, `orientation.rs`, `permute.rs`, `refinement.rs`, `sphere.rs`), plus `bin/regge_4d.rs` and `fixtures/regge_4d_receipt.json`.
  - `code/rust/sciences/physics/relativity/general_relativity/certified_dihedral.rs` (298 lines), `metric_hinge_transport.rs` (780 lines), `regge_deficit_holonomy.rs` (768 lines, `#![forbid(unsafe_code)]`), `simplicial_dynamics.rs` (545 lines).
  - Tier B exact finite modules: `causal_set.rs` (195 lines), `loop_quantum_gravity.rs` (166 lines), `spin_foam.rs` (266 lines, `SU(2)_2` over `Q(sqrt(2))`).
  - `certified_authority_fence.rs` (432 lines) — verifies `engine_types::CertifiedAuthority` is unreachable from `omega_general_relativity`.
- **Mathematical / Engineering Role:** Supplies exact rational (`BigRational` / `i128` ratio) 4D simplicial geometry: `S^4` 240-pentatope Kuhn boundary closure (`chi = 2`), Coxeter-Freudenthal 1-to-16 volume-preserving refinement, Barrett-Crane simplicity (`pfaffian(Sigma) == 0`), contracted tetrahedron closure, `SO(4, Q)` Pythagorean hinge holonomy, rational proxy `Sum A_h^2 ||U_h - I||_F^2`, `RationalDefectPredicate` (`(S - S_EH)^2 <= (C a^2)^2`), `Q/Z` declared hinge turns with ordered `SO(4, Q)` boundary word cancellation, and exact `Q` oriented-bivector boundary Bianchi identities (`ReggeFourSimplex::boundary_bianchi`, `CauchySlice` relaxation).
- **Terms & Assumptions Brought:**
  - Euclidean `Q^4` chart coordinates per pentatope with consistent squared edge lengths; does **not** evaluate classical Regge `Sum A_h eps_h` in `Q` (because `arccos` is non-rational; uses rational interval enclosures in `certified_dihedral.rs` or the Frobenius proxy in `exact_regge/action.rs`).
  - `metric_hinge_transport.rs` requires `cos^2 theta` and `sin^2 theta` to admit rational square roots (`sqrt_exact`).
  - `simplicial_dynamics.rs` relaxation operates on declared `CauchySlice` triad fluxes, not continuum Einstein evolution.

### 2.2 Discrete Cartan-Regge Tetrad Dressing & Non-Abelian DFM
- **Paths:**
  - `dag/derivations/24_dressing_field/ravera_dfm_dossier.md` (`§3.2`, `§3.9`, lines 234-261, 295-383) and `README.md`.
  - `fm/lean/Math/LinearAlgebra/RaveraDfmTree.lean` (89 lines, Lake-registered constructive `Q` `Mat2Rat` triangle tree-chord factorization).
  - `fm/lean/Studies/RaveraDfmFiniteToContinuum.lean` (lines 281-385: `mat2_mul_assoc`, `mat2_mul_id`, `spanning_tree_nonabelian_mat2_factorization`, `lorentz_boost_preserves_minkowski_and_det_one`, `cartan_regge_tetrad_dressed_metric_invariance`, `cartan_regge_hinge_holonomy_and_bianchi_witness`).
  - `atlas/archive/quantum_like_files/code/nonabelian_dfm_control.py` (560 lines, `QM-213`) and `holonomy_bridge_control.py` (725 lines, `QM-207..211` `tree_gauge` and 3-layer `residual_import_ledger`).
  - Rust twins: `code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs` (`tfqm_ravera_dfm`, 918 lines), `verification/quantum_import_finite_maps/ravera_dfm_finite_to_continuum.rs` (915 lines), `verification/campaigns/ravera_dfm.rs` (63 lines).
- **Mathematical / Engineering Role:**
  - Frame-dressed simplicial metric `g_sigma = e_sigma^T eta e_sigma` and dressed discrete affine transport `Gamma_{sigma,sigma'} = e_sigma^{-1} Omega_{sigma,sigma'} e_{sigma'}` with exact metric compatibility `Gamma^T g_sigma Gamma = g_{sigma'}` and gauge-invariant hinge trace `Tr(H) = 16/3 != 4` (4D) / `10/3 != 2` (2D boost plane).
  - Borel `B_2(Q) = T \ltimes N` two-stage hierarchical dressing (`u_N` then `u_T`), `LocalGreen`/`GlobalRed` classification (`GaugeTrivial`, `FlatNontrivial`, `Curved`) on punctured diamond `G_diam`, and poset `P_5` DGA curvature `K = bA + A \cup A` with exact discrete Bianchi `D_A K = bK + A \cup K - K \cup A = 0`.
  - Three-layer `residual_import_ledger` discipline separating finite computed invariant, Cauchy completion import (`completeness of R`), and residual structural import.
- **Terms & Assumptions Brought:**
  - Lean 4 Cartan-Regge theorems hold **only** in the 2x2 rational Lorentz boost plane `lorentzBoost2 beta` (`1 - beta^2 != 0`) and on one fixed `Mat2Rat` triangle (`RaveraDfmTree.lean`).
  - `nonabelian_dfm_control.py` is restricted to `B_2(Q)` on fixed 4-vertex `G_diam` and 5-vertex `P_5`.

### 2.3 Finite Horizon Report-Fibre, Spin-Structure Lift & Boost Obstruction
- **Paths:**
  - `dag/derivations/12_black_holes/README.md`, `der_12800_report_fibre.md`, and receipts `report_fibre_verification.json` (18 theorems) and `fibre_size_invariance_verification.json` (13 theorems); Rust twin `code/rust/sciences/physics/quantum_physics/verification/report_fiber.rs`.
  - `code/rust/sciences/physics/quantum_physics/gravity/spin_structure_obstruction.rs` (561 lines).
  - `atlas/archive/quantum_like_files/code/finite_qm_expressibility_and_measurement_control.py` (Part I Class III(b), lines 365-410) and `code/rust/sciences/physics/quantum_physics/verification/campaigns/{lorentz_boost.rs, boost_composition.rs, causal_order.rs}`.
  - `fm/lean/Math/MathematicalPhysics/ReggeFiniteAction.lean` (55 lines, 6 theorems including `zero_action_does_not_imply_flat` and `declared_areas_change_action`).
- **Mathematical / Engineering Role:**
  - `DER-12800`/`12802`: Separates bulk state reversibility (`U : alpha -> alpha` with two-sided inverse) from outside report read-back (`g : beta -> alpha` with `g(r x) = x`): `readBack_after_step_iff`, `mass_keeping_not_injective`, `hadamard_no_integer_linear_left_inverse` (the matrix inverse needs `1/2` coefficients), and `hadamard_reads_back` (integer division recovers both coordinates on the image).
  - `spin_structure_obstruction.rs`: Exact `SO(3, Q) -> SU(2)` lifts on finite 2-complexes (`MAX_CELLS = 16`), computing cellular `w_2` in `F_2` and exhaustive `2^E` flat spin lifts modulo vertex gauges — directly complements `REGGE_WALK.md §"Beyond involutions, spin lifts, and readout families"`.
  - Class III(b) & `boost_composition`: Exact Euclidean Gram excess `Tr(Lambda(beta)^T Lambda(beta)) - 4 = (4*beta / (1 - beta^2))^2 > 0`, Killing trace sign `Tr(K_x^2) = +2 > 0` vs `Tr(J_z^2) = -2 < 0`, and non-collinear Thomas-Wigner rotation.
  - `ReggeFiniteAction.lean`: Core algebraic finite Regge sum `Sum A_h * deficit_h` and counterexample showing zero action does not force zero deficits (requires porting off Mathlib onto `GR002.ExactRat`).
- **Terms & Assumptions Brought:**
  - `DER-12800`/`12802` are finite constructive models (`horizon` = report without read-back); no claim on astrophysical black holes, Hawking radiation, or Page curves.
  - `spin_structure_obstruction.rs` refuses complexes with `> 16` vertices/edges, curved faces, or edges without rational spin lifts.
  - `ReggeFiniteAction.lean` supplies no geometric realizability or continuum-convergence theorem.

### 2.4 LGGR Obstruction & Observer-Directed Colimit No-Go
- **Paths:**
  - `fm/lean/Studies/WorldLGGRWitness.lean` (267 lines, `ObserverWorld.LGGRWitness`; duplicate at `lean4/Lggr/WorldLGGRWitness.lean`).
  - `fm/lean/Studies/WorldObserverDirectedColimitNoGo.lean` (635 lines, `ObserverWorld.ObserverDirectedColimitNoGoW84`).
- **Mathematical / Engineering Role:**
  - `WorldLGGRWitness.lean`: Packages `ExactLGGRWitness` (`P.ZeroRel left right`, `localCongruent`, `globalSeparated`) and dichotomy `exactPairFactorOrLGGRWitness` (either `(diagnostic, global)` factors through `P.ResidualQuotient`, or an `ExactLGGR` witness exists).
  - `WorldObserverDirectedColimitNoGo.lean`: Formalizes `ZeroRefines fine coarse`, `reverse_unique_factor`, `StrictRefinement.no_forward_factor`, finite `n^2` chain bound (`strict_refinement_steps_le_sq`), `Nat` prefix non-attainment (`ghost_unrealized`), and explicit `ScopeFence` (`frozenDirectedColimitClaimed := false`, `topologyOrPhysicsClaimed := false`, `authorityEffect := .none`).
- **Terms & Assumptions Brought:**
  - `exactPairFactorOrLGGRWitness` uses `Classical.choice` (`Classical.byContradiction`, within `GR002/AxiomAudit.lean` allowed core axioms `[propext, Classical.choice, Quot.sound]`).
  - Standalone reconstruction in `GR002` replaces `PrimitiveDifference` / `WorldObserverFunctoriality` imports with self-contained core definitions on the same terms.

---

## 3. Indirectly Useful / Comparison-Map Only Sources

| Source | Exact Path | Verified Content | Why Indirect / Comparison-Map Only |
|---|---|---|---|
| `QM-229` Weak-Field PPN & `QM-230`/`231` | `atlas/archive/quantum_like_files/code/regge_gravity_ghz_chern_control.py` + `quantum_physics/gravity/regge_gravity_ghz_chern_finite_maps.rs` | Exact `Q` PPN light-deflection `(1+gamma)/2`, Mercury perihelion `(2+2*gamma-beta)/3` (`[42.97, 42.99]` arcsec/century), `QM-230` GHZ/4-tick PW/phase-damping, `QM-231` QWZ/Haldane | **Naming trap:** contains **zero Regge calculus**; weak-field PPN solar-system GR benchmark & toy clock comparison only |
| `QM-218` Page-Wootters Clock Dressing | `atlas/archive/quantum_like_files/code/page_wootters_tsirelson_wigner_control.py` + `campaigns/page_wootters.rs` | `Z_4` clock dressing `D^dagger W D = S_C (x) I_2` over `Q(i)`, Tsirelson SOS, `(Z_3)^2` Wigner | Useful relational-time comparison for WdW constraint (`wdw_constraint.py`), not simplicial Regge geometry |
| `DER-12801` HaPPY 20-Qubit Mincut | `dag/derivations/12_black_holes/der_12801_happy_mincut.md` + `evidence/lean_receipts/happy_mincut_verification.json` & `happy_three_readings_verification.json` | 20-qubit HaPPY pentagon star patch: of 380 contiguous intervals, **340** have `S(A) = mincut` and **40** have `S(A) = mincut - 1` (kept as controls), 0 above | Negative-control comparison showing finite stabilizer entropy falls strictly below min-cut; continuum RT stays imported (`ADS-RT-2006-SOURCE`) and toy-to-duality stays open (`ADS-HAPPY-TOY-NOT-DUALITY-GAP`) |
| Weighted Spectral Pairing | `fm/lean/Math/MathematicalPhysics/WittenPairing.lean` (42 lines, `import Std`) | `traceWeight w`, `paired_trace`, `weight_independent`, `zero_index_with_ground_modes` | Relevant only as a comparison/companion to `GR002/HodgeDiracSUSY.lean` showing zero Witten index does not mean empty ground sector |
| Tier C `f64` Regge / DEC | `omega_general_relativity/{cayley_menger, dihedral_angles, regge_calculus, regge_action, einstein_hilbert_action, regge_4d, field_equation, curvature_tensor, ricci_curvature, scalar_curvature, schlafli, initial_value_formulation, hamiltonian_constraint, quantum_regge, dec_laplacian, dirac_operator_discrete, discrete_spacetime}.rs` | Floating-point (`f64`, `acos`/`sqrt`) numerical Regge, DEC Laplacian, ADM slab, and discrete Dirac | Useful numerical cross-check/comparison against `certified_dihedral.rs` and `gr_l1`; **forbidden** inside exact rational certification |
| `U(1)` Graph & Embedding Relativity | `quantum_physics/geometry/{u1_graph_connection.rs, u1_gauge_triviality.rs, embedding_relativity.rs}`, `quantum_physics/gravity/{finite_spinfoam*.rs, quantum_regge_bridge.rs, spin_area_spectrum.rs}`, `campaigns/{regge_gravity.rs, embedding_relativity.rs}` | Exact `GaussianRat` `U(1)` tree-gauge, cyclotomic embedding positivity dependence, `Z[zeta_12]` spinfoam boundary unitarity | Comparison patterns for cochain gauge fixing and spin-area/WdW discretization |
| Generic Engineering Templates | `atlas/archive/quantum_like_files/code/dressed_qed_g2_control.py` (`RationalInterval`), `code/rust/sciences/physics/verification/least_action_replay/` | `RationalInterval` enclosure pattern; Rust subprocess/SHA-256 Lean replay harness (targets Lean `4.35.0`) | Physics out-of-scope; interval/replay patterns only |

---

## 4. Out-of-Scope / Quarantined Sources

1. **`fm/lean/Studies/ReggeWdwCore.lean` (557 lines, Quarantined — Do NOT Import):**
   - Unregistered in `lakefile.toml`, no `#print axioms`, and contains misleadingly named vacuous/false `Prop` definitions:
     - `QuantumContinuumSpacetimeObstruction : Prop := ∀ (M : Type), ∃ (g : M → M), g ≠ id` (line 95) — **unproved** as a theorem and **false** for `M = Unit` or `Empty`.
     - `CoupledBoltzmannWeightPositivityPredicate (S_total : Nat) : Prop := S_total ≥ 0 → True` (lines 331-332) — vacuous `→ True`.
     - Most remaining theorems are tautological wrappers (`h_eq`, `funext s; exact h_step s`, `Nat.zero_le _`, `rfl`). Only `simplicial_u1_gauge_transformation_invariant` (lines 315-322) is non-tautological, and `GR002.SimplicialComplex` already covers simplicial cochain invariance more rigorously.
2. **11 Tier D `AUTHORING_QUALITY: human_llm_best_effort_slop` Scaffolds in `omega_general_relativity` (Quarantined):**
   - `bi_crossed_product.rs`, `causal_dynamical_triangulation.rs`, `connection.rs`, `cosmological_constant.rs`, `gauge_transformation.rs`, `holonomy.rs`, `quantum_group_symmetry.rs`, `spectral_triple.rs`, `spin_connection.rs`, `spinor_field.rs`, and `tetrad_formalism.rs` (only minimal `degree`/`label`/`BoundaryRecord_*` scaffolds; note `tetrad_formalism.rs` adds only a small integer `MinkowskiLeg` check). Do not treat as physical implementations.
3. **Standard Model, Atomic & Perturbative QFT Controls (`atlas/archive/quantum_like_files/code` & `fm/lean/Studies/RaveraDfmFiniteToContinuum.lean` §§3.6–3.7):**
   - Out-of-scope for GR: `electroweak_dfm_weinberg_control.py`, `qed_weak_hadronic_control.py`, `dirac_ward_takahashi_control.py`, `dressed_qed_g2_control.py` (physics), `vacuum_polarization_lamb_shift_control.py`, `symanzik_two_forest_bphz_control.py`, `qcd_beta0_wilson_confinement_control.py`, `algebraic_bound_state_spectra_control.py`, `atomic_dirac_lamb_hartree_fock_control.py`, `pauli_spin_statistics_graph_control.py`, `context_parity_control.py`, `quadratic_readout_control.py`, `foundational_derivation_closure_control.py`, `four_wall_reconstruction_and_operad_control.py`, `review_controls.rs`, `sign_controls.rs`, and the 10 EW/CKM/anomaly theorems in `RaveraDfmFiniteToContinuum.lean`.
4. **Non-GR Rust Crates & Subtrees (`code/rust/sciences/physics/quantum_physics/`, ~590+ files):**
   - Out-of-scope for GR: `mub/` (`omega_mub`, 173 files), `electrodynamics/` (`omega_qed`), `chromodynamics/` (`omega_qcd`), `majorana/` (`engine_majorana`), `fermion_sign_problem/` (`tfqm_fsp`), `foundations/chsh_norm_admission/` (`tfqm_chsh_norm_admission`), `semiclassical/classical_action_wave/`, `states/tensor_composition/`, `verification/gleason_checks/`, `channels/`, `computing/`, `error_correction/`, `foundations/{bell, born_rule, contextuality, gauge_selection, reconstruction}/`, `histories/`, `information/`, `many_body/`, `matter/`, `measurement/`, `observables/`, `obstructions/`, `refinement/`, `representations/`, `scattering/`, `states/`, `supplements/`, `data/`.

---

## 5. Explicit Documentation of 2026-10-21 `ravera_dfm_dossier.md` Errata & Open `TFQ-1137`

`dag/derivations/24_dressing_field/ravera_dfm_dossier.md` (lines 298-383) contains a mandatory 2026-10-21 Unified DAG audit table and 7 explicit errata that MUST constrain every integration into `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/`:

| Record / Erratum ID | Source Claim vs. Audited Status | Verified Technical Defect / Scope Limit |
|---|---|---|
| `TFQ-1134` (`DFM-P3.9-BOOST`) | `PROVED_LEAN` -> **`PROVED_LEAN`** | Holds **only** for the 2x2 boost matrix `lorentzBoost2 beta` (`1 - beta^2 != 0`) in `fm/lean/Studies/RaveraDfmFiniteToContinuum.lean:346-357`. |
| `TFQ-1135` (`DFM-P3.9-TRANSPORT`) | `PROVED_LEAN` -> **lowered to `PROVED_PROSE`** | Dressed affine transport `Gamma_{sigma,sigma'} = e_sigma^{-1} Omega_{sigma,sigma'} e_{sigma'}` is verified in prose (`§3.9` item 2) and Rust/Python replays, not as a 4D Lean theorem. |
| `TFQ-1136` (`DFM-P3.9-HINGE`) / `ERRATUM (DFM-BIANCHI-GRIBOV-LEAN)` | `PROVED_LEAN` -> **lowered to `COMPUTATIONALLY_CHECKED`** | Lean `cartan_regge_hinge_holonomy_and_bianchi_witness` (`lines 365-385`) checks `h1 = lorentzBoost2(1/2)` (`Tr = 10/3 != 2`) and `bianchi_loop = h1 * h2 * h2_inv * h1_inv = id` in the 2x2 boost plane — cancellation of a word against its inverse. The 4D simplicial 3-cell Bianchi construction remains open. |
| `TFQ-1106` (`DFM-P3.2-TWO-STAGE`) | `PROVED_LEAN` -> **lowered to `COMPUTATIONALLY_CHECKED`** | Lean `spanning_tree_nonabelian_mat2_factorization` (`RaveraDfmTree.lean`, `RaveraDfmFiniteToContinuum.lean:289-332`) treats one fixed `Mat2Rat` triangle, not full Borel `B_2(Q) = T \ltimes N` two-stage hierarchy (which lives in `nonabelian_dfm_control.py` and Rust). |
| `TFQ-1130`, `TFQ-1131` (`§3.8` Gribov / `SU(3)`) | `PROVED_LEAN` -> **lowered to `COMPUTATIONALLY_CHECKED`** | Lean `su3_diagonal_klein_four_landau_gribov_copies` checks diagonal rational triples (`landau_anti_herm := (d1-d1)+(d2-d2)+(d3-d3) = 0`), and `spanning_tree_dfm_eliminates_gribov_copies` works in commutative nonzero `Rat`, **not** `SU(3)`. |
| `ERRATUM (DFM-CODE-PATHS)` | Legacy paths invalid | Dossier cites nonexistent `code/ravera_dfm_dossier_replay.py` and `rust/ravera_dfm_finite_to_continuum.rs`. Actual post-reorg paths in this checkout are `code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs` (`tfqm_ravera_dfm`) and `code/rust/sciences/physics/quantum_physics/verification/quantum_import_finite_maps/ravera_dfm_finite_to_continuum.rs` (plus `campaigns/ravera_dfm.rs`). |
| **`TFQ-1137` (`DFM-REGGE-GRAVITY-FENCE`)** | **`OPEN` -> `OPEN`** | **Explicit open fence (`ravera_dfm_dossier.md:381`):** constructing a full 4D Regge simplicial geometry, deriving hinge transport from its edge-length data, and constructing a `Spin^+(1,3; Q(i))` spin-frame dressing preserving the coupled discrete Dirac action around curved 2-hinges remains **uncompleted**. Rational 2x2 boost and `Tr(H)=16/3` examples do not perform that construction. |

*(Other 2026-10-21 errata recorded in `ravera_dfm_dossier.md:352-357`: `DFM-LEAN-NAMES`, `DFM-ANOMALY-COEFFICIENT`, `DFM-QEM-CONVENTION`, `DFM-ROOT-CONJUGATION` `g(v_0) U^dress g(v_0)^{-1}`, and `DFM-CLOCK-IDENTITY` `D^dagger W D = S_C (x) I_S`.)*

---

## 6. Claim-Discipline 4-Part Summary

1. **What this triage supports:**
   - Verified enumeration of all 733 files across the 11 requested paths (zero cross-branch diffs across `8dec767918` / `27f89173e` / `main` `d7fe5050d` / `origin/main` `a32f21cbe` / `feat/gr-review-2026-11-26` `9d630d6a6`), direct source-first classification separating exact rational/constructive core assets from comparison-map items and quarantined scaffolds/vacuous definitions, and exact transfer of the 2026-10-21 `ravera_dfm_dossier.md` errata and open `TFQ-1137` scope fence.
   - Milestone M4 integrates the Python domain/application slices (`src/gr_l1/domain/cochain/nonabelian_dfm.py`, `src/gr_l1/domain/presheaf/horizon_report_fibre.py`, `src/gr_l1/application/pipelines/presheaf_lp_coupling.py`), regression tests (`code/tests/test_dfm_horizon_lggr_coupling.py`), baseline fixes (`test_pr601_review_regressions.py`, `higgs_certificate.py`), and documentation/claim-ledger updates alongside parallel M2 (`GR002` Lean) and M3 (`rust_bridge`) slices, while keeping `TFQ-1137` explicitly `OPEN`.
2. **What this triage does not support:**
   - Does not establish that the triaged Rust crates (`omega_general_relativity`, `tfqm_ravera_dfm`, `engine_quantum_physics`) or root Lean modules compile and pass in the new integration worktree, nor does it close `TFQ-1137`, continuum Regge convergence, or Lorentzian 4D dynamical Einstein equations.
3. **The narrowest defensible claim:**
   - Across the 733 inspected files, a well-defined subset (`omega_general_relativity` Tier A/B exact modules, `tfqm_ravera_dfm`, `spin_structure_obstruction`, `lorentz_boost`/`boost_composition`, `nonabelian_dfm_control.py`, `holonomy_bridge_control.py`, `DER-12800`/`12802`, and five Lean 4 targets `ReggeFiniteAction`, `RaveraDfmTree` + 2D Cartan-Regge slice of `RaveraDfmFiniteToContinuum`, `WorldLGGRWitness`, `WorldObserverDirectedColimitNoGo`, plus `WittenPairing` as comparison-map) is structurally compatible with `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/`'s exact rational / Core Lean 4.33.0 architecture once `ReggeFiniteAction` is ported off Mathlib and `ReggeWdwCore.lean` plus Tier D scaffolds are excluded.
4. **The next test needed:**
   - Complete M5 cross-milestone verification and Tier 5 adversarial checks across M2 (`GR002` Lean + `AxiomAudit.lean`), M3 (`rust_bridge` + `cargo test --offline`), M4 (`ruff`, `mypy`, `test_quality_gate.py`, unit & E2E prose suites), and E2E Tiers 1–4 in `C:\Users\a343o\.gemini\antigravity\worktrees\omega_codex\gr_physics_integration_2026_11_28` before committing on `feat/gr-physics-integration-2026-11-28`.
