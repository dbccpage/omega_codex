# DER-15009 · Gate 0 (`H_correspondence`): finite translation maps, witness transport, nonabelian shadow collisions, and Regge-to-cut correspondence limits

Gate 0 (`H_correspondence`) of the Hypothesis H (`v4`) campaign on `S0_lean_core_host` (`OWE-01`), anchored on Stage 5 (`DER-14502`, `WitnessedDifference.LocalGlobalObstructionSchema`), Stage 6 (`DER-14600..14603`), Stage 7 (`DER-14701`, `WitnessedDifference.NonabelianCurvatureShadow` at `17dab78bac882bfba8a4562b76df6bfb1da43496`), Milestone 8 (`DER-12801`, `BlackHoles.HappyMincut`), and Milestone 10 (`DER-13002`, `Reasoning.ReportDescent`; `DER-13004`, `Reasoning.ReportClosure`), together with a core-compatible algebraic port from read-only reference `theory_of_finite_quantum_mechanics@89389282188f427b2e5fb7ffa49d867f7972074e` (`lean4/AdsReggeAreaRtGap.lean`).

## 1. Record

| Field | Value |
|---|---|
| Node | `DER-15009` (Wave 1, Gate 0 / `H_correspondence`) |
| Lean 4.33.0 core module | [`fm/lean/WitnessedDifference/FiniteCorrespondenceGate.lean`](../../../lean4/WitnessedDifference/FiniteCorrespondenceGate.lean) (`WitnessedDifference.FiniteCorrespondenceGate`) |
| Checked theorems | `40` exported theorems (every `#print axioms` output strictly within `{propext, Quot.sound}`; zero Mathlib, `sorry`, `admit`, `native_decide`, or `Classical.choice`) |
| Executable finite Rust replay | [`code/rust/math/information_theory/information/finite_correspondence_gate.rs`](../../../code/rust/math/information_theory/information/finite_correspondence_gate.rs) (exact `i128` / `CheckedRat`, zero `f32`/`f64`, 100% `checked_*`, `try_from`, and bounds-checked slice lookups returning typed `Refused`) |
| Rust check suite | [`code/rust/checks/checks_g07/tests/test_finite_correspondence_gate.rs`](../../../code/rust/checks/checks_g07/tests/test_finite_correspondence_gate.rs) (`4/4` tests) |
| Lean statement-mutation suite | [`code/rust/checks/checks_g09/tests/test_finite_correspondence_gate_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_finite_correspondence_gate_mutations.rs) (`6` single-theorem source mutations `M01`..`M06`, 6 mutated source files rejected by the compiler under `OMEGA_TEST_LEAN_MUTATIONS=1`) |
| Terms (`holds_on`) | `S0_lean_core_host` (`OWE-01`) only — zero new `terms_catalog` keys, zero growth in `main_line_distinct_terms`, zero new `DERIVED_CONDITIONALLY` nodes |
| External API spend | `$0.00` (cap `$40.00`) |
| Layer | Formal finite distinction, translation-descent criterion, and explicit algebraic collision countermodels; nothing here claims continuum differential geometry, dynamical Regge or Einstein equations, or an AdS/CFT duality |

## 2. Distinction, Operation, and Witness-Preservation Matrix

Gate 0 applies `Reasoning.ReportDescent` and `WitnessedDifference.LocalGlobalObstructionSchema` directly to candidate finite translations across the three legs of Hypothesis H:

| Proposed finite translation | Source carrier & required distinctions / operations | Target carrier & readout | Gate 0 result | Exact witness |
|---|---|---|---|---|
| Binary obstruction-status map (`SystemTranslation`) across reasoning (`DER-13004`), QM `Z/2` contextuality (`DER-116` / `DER-14603`), and abelian square gauge (`DER-361`) | Local-vs-global obstruction status (`GlobalExists` vs inhabited `ObstructionWitness`) | Binary obstruction status `Bool` / `LocalGlobalSystem` witness transport | **Preserved** on coarse binary status; **collides** on finer domain/operation identity | `shared_schema_positive_and_boundary` (positive transport between obstructed systems and between gluing controls; no transport from obstructed to gluing); `binary_status_translation_collides_on_domain_tag` (`(0, 2)` collision) |
| Nonabelian frame transport (`DER-14701`, `DER-12703`) -> abelian `Int` / `Z/2` / Stage 5 `H1Class` shadow | Nonabelian composition `Bij.trans`, commutator `[K, L]`, loop holonomy, and flatness (`FlatFrameGraph`) | `(S.eval loop, S2.eval loop, classOf shadowCochain)` over `Int x Bool x H1Class` | **Refuted by finite collision** for EVERY `(S, S2)` shadow pair | `z5SwapShadowCollision` (`0 != 1`), `z5AffineShadowCollision` (`0 != 4`), `fold4ShadowCollision` (`0 != -1`), `no_systemTranslation_nonabelian_to_abelian_shadow`, `bouquet_commutator_shadow_collision` |
| Finite Regge squared-link geometry -> combinatorial graph-cut presentation `F` (`TFQM@8938928218` port) | Metric admissibility (`s_i > 0`, Heron `16 A^2 > 0`), hinge squared area `A_h^2`, apex angle dot, full-turn deficit, and uniform holonomy-weighted Regge action | `GraphCutPresentation` (`vertexCount`, `linkCount`, `hingeCount`, `unitBondWeight`, `cutProfile`) | **Refuted by finite collision** on identical combinatorial cut skeletons | `reggeCutHexStarAreaCollision` (`9/8 != 3/2`), `reggeCutHexStarApexDotCollision` (`3 != 0`), `reggeCutHexStarDeficitCollision` (`0 != -1/2`) on `W_6`; `reggeCutPentatopeMetricCollision` (`9/2 != 15/8`) and `reggeCutPentatopeHolonomyCollision` (`0 != 9/2`) on `K_5`; `no_uniform_hinge_to_bond_unit_dictionary` (`1/4` vs `3/4`) |
| HaPPY boundary intervals `(start, len)` (`DER-12801`) -> fixed-background bulk curvature scalar `kappa = 0` | Boundary subregion minimal bond cut `intervalMincut start len in {1..5}` | Single background curvature parameter `kappa = 0 : Q` | **Refuted by finite collision** for EVERY function `f : Q -> Nat` | `happyFixedBackgroundCollision` (`(2, 1)` vs `(2, 2)`: `1 != 2`), `no_fixed_background_regge_function_matches_all_subregion_cuts` |

## 3. Technical Summary of Checked Constructions

### 3.1 Finite Translation Descent and `CompleteLocalGlobalSystem` (`Section 1`)

- `TranslationMap A B`, `PreservesDistinction T readout`, `FactorsThrough T readout`, and `TranslationCollision T readout` cast any cross-domain unification map as an exact fibre-constancy test.
- `collision_refutes_preservesDistinction` and `collision_refutes_factorsThrough` show that any single colliding pair `(left, right)` with `T.map left = T.map right` and `readout left != readout right` blocks target recovery.
- On finite carriers `Fin n`, `finite_translation_factors_iff_descends`, `finite_translation_preserves_iff_fibre_constant`, `finite_translation_factors_iff_no_collision`, and `translationCompleteSystem` constructively equate target factorization with emptiness of `TranslationCollision` via `ReportDescent.findVal` (zero `Classical.choice`).
- `SystemTranslation S1 S2` transports both global sections and obstruction witnesses; `no_systemTranslation_obstructed_to_gluing` refutes any `SystemTranslation` from an obstructed `LocalGlobalSystem` to a gluing one.

### 3.2 Collision Family 1 — Nonabelian Frame Curvature vs Abelian Shadows (`Section 3`)

Anchored directly on `WitnessedDifference.NonabelianCurvatureShadow` (`17dab78b`, `DER-14701`):

- On `SquarePlaquetteConn X := Fin 4 -> Bij X X` over `squarePlaquetteGraph`, `jointAbelianShadowMap S S2` records `(S.eval loop, S2.eval loop, classOf squarePlaquetteGraph (shadowCochain F S))`.
- For EVERY `S : AbelianIntShadow` and EVERY `S2 : AbelianMod2Shadow`, `jointAbelianShadowMap_on_commutator` evaluates every commutator plaquette `squareCommutatorConn K L` to `(0, false, zeroClass squarePlaquetteGraph)`, colliding with `flatSquareConn`.
- **Lean witnesses:**
  - `Fin 5` (`swap01Bij`, `z5WitnessBij`): `[swap01Bij, z5WitnessBij] = (0 1 2)` moves `0 -> 1 != 0`, `FlatFrameGraph` vs `not FlatFrameGraph` (`z5_swap_abelian_shadow_collision_refutes_descent`).
  - `Fin 5` (`affineFlip01Bij`, `z5WitnessBij`): genuinely affine `4 x + 1 mod 5` gives `[affineFlip01Bij, z5WitnessBij] = (0 4)(1 2)` moving `0 -> 4 != 0` (`z5_affine_abelian_shadow_collision_refutes_descent`).
  - `V4 = Int^4` (`fold01Bij`, `fold02Bij`): `[fold01Bij, fold02Bij]` sends `e4_1 -> -e4_0` (`w`-coordinate `0 != -1`, `fold4_abelian_shadow_collision_refutes_descent`).
  - `SystemTranslation` obstruction: `no_systemTranslation_nonabelian_to_abelian_shadow` refutes any obstruction-preserving `SystemTranslation` from either curved `frameGraphLocalGlobalSystem` to its `abelianCochainLocalGlobalSystem` shadow cochain (which admits an exact global potential `phi`).
  - `Fin 2` `ReportDescent` binding (`z5_fin2_shadow_report_descent_fails`) and two-generator bouquet (`b_1 = 2`) collision (`bouquet_commutator_shadow_collision`).
- **Rust exhaustive replay (`audit_nonabelian_shadow_collisions`):**
  - $S_5 \times S_5$: `14,400` ordered pairs = `840` flat + **`13,560` curved**, with **`13,560 / 13,560`** invisible to abelian `H1Class` and mod-2 shadows (`14,400 / 14,400` even parity).
  - Distinct $SO(4, \mathbb{Z})$ `foldTurn4` operators (`12`): `144` ordered pairs = `48` flat + **`96` curved**, with **`96 / 96`** invisible to abelian shadows.
  - `twoGenBouquetGraph`: `121 / 121` integer 1-cochains on `[-5..5]^2` tally `0` around `bouquetCommutatorWalk`.

### 3.3 Collision Family 2 — Regge-to-Cut Correspondence `F` and `TFQM@8938928218` Porting Provenance (`Sections 4–5`)

- **Read-only source revision:** `theory_of_finite_quantum_mechanics@89389282188f427b2e5fb7ffa49d867f7972074e`, `lean4/AdsReggeAreaRtGap.lean` (Lean 4.35 + Mathlib).
- **Ported cleanly to Lean 4.33.0 core (zero Mathlib, over `FiniteHermitianization.Q` and `BlackHoles.HappyMincut`, zero banned phrases):**
  - `simplicial_regge_vs_happy_network_carrier_counts`,
  - `happy_mincut_value_distribution_380` (`380` intervals distributed `(50, 90, 110, 100, 30)` across `{1, 2, 3, 4, 5}`),
  - `no_uniform_hinge_to_bond_unit_dictionary` (`1/4` vs `3/4` derived directly from Heron's squared-link formula `heronAreaSq 1 1 2` and `heronAreaSq 2 2 2`),
  - `linear_area_subdivision_invariant`, `sq_area_subdivision_scales_inv_m`, `sq_area_subdivision_defect_formula`, `sq_area_subdivision_defect_pos`, and `midpoint_and_barycentric_subdivision_witnesses`,
  - `regge_action_linear_in_holonomy_defect`, `regge_curvature_variation_vs_happy_subregion_variation`, and `no_fixed_background_regge_function_matches_all_subregion_cuts` (strengthened to all `f : Q -> Nat` plus affine maps over `Q`).
- **Newly constructed Gate 0 Regge-to-cut correspondence collisions (`reggeToCutTranslation`):**
  - **6-triangle star wheel `W_6`** (`7` vertices, `12` links, `6` hinges; exact exhaustive mincut profile `[3, 4, 5, 4, 3]` for contiguous boundary arcs `k = 1..5`):
    - `flatHexStarRegge`: `6` admissible equilateral hinges `(1, 1, 1)` (`heron16 = 3 > 0`, `totalAreaSq = 9/8`, `apexDotSum = 3`, `declaredDeficitFullTurn = 0`),
    - `curvedRightHexStarRegge`: `6` admissible right-isosceles hinges `(1, 1, 2)` (`heron16 = 4 > 0`, `totalAreaSq = 3/2`, `apexDotSum = 0`, `declaredDeficitFullTurn = -1/2`),
    - Identical image `hexWheelCutSkeleton` under `reggeToCutTranslation`; refutes `PreservesDistinction`, `FactorsThrough`, and `Fin 2` `ReportDescent.Descends` (`16 * totalAreaSq` = `18` vs `24`).
  - **4-simplex `K_5` pentatope** (`5` vertices, `10` links, `10` hinges; exact exhaustive bipartition mincut profile `[4, 6, 6, 4]` for subset sizes `1..4`):
    - `orthogonalPentatopeRegge 1` (`totalAreaSq = 9/2`) vs `regularPentatopeRegge 1` (`totalAreaSq = 15/8`) collide under `reggeToCutTranslation` (`reggeCutPentatopeMetricCollision`),
    - `orthogonalPentatopeRegge 0` (`uniformAction = 0`) vs `orthogonalPentatopeRegge 1` (`uniformAction = 9/2`) collide under `reggeToCutTranslation` (`reggeCutPentatopeHolonomyCollision`).
  - **Reverse direction (`happyFixedBackgroundCollision`):** fixed background curvature `kappa = 0` identifies HaPPY intervals `(2, 1)` and `(2, 2)` whose minimal cuts are `1 != 2`.
- **Left unresolved / outside Gate 0:** dynamical simplicial Schlafli variation (`Test 1b`, `DER-15010..15012`, `OWE-10701`), signed HaPPY partner-correction memory and `D_5` orbit mechanism classification (`Test 3`, `DER-15040..15042`), continuum Ryu-Takayanagi area formulas (`ADS-RT-2006-SOURCE`), and dynamical Einstein equations (`IMG-08`).

## 4. Lean, Rust Replay, and Statement-Mutation Correspondence

| Lean theorem group (`FiniteCorrespondenceGate.lean`) | Rust check (`test_finite_correspondence_gate.rs`) | Killed statement mutations (`test_finite_correspondence_gate_mutations.rs`) |
|---|---|---|
| `collision_refutes_preservesDistinction`, `collision_refutes_factorsThrough`, `finite_translation_factors_iff_no_collision`, `translationCompleteSystem_global_iff_no_collision`, `no_systemTranslation_obstructed_to_gluing`, `shared_schema_positive_and_boundary`, `binary_status_translation_collides_on_domain_tag` | `gate0_finite_translation_descent_and_shared_schema_boundary`, `gate0_checked_arithmetic_and_refusal_paths` | `M01_fcg_collision_claims_factorsThrough`, `M02_fcg_shared_schema_claims_obstructed_to_gluing` |
| `flatSquareFrame_is_flat`, `commutator_frame_not_flat`, `jointAbelianShadowMap_on_commutator`, `z5_swap_abelian_shadow_collision_refutes_descent`, `z5_affine_abelian_shadow_collision_refutes_descent`, `fold4_abelian_shadow_collision_refutes_descent`, `no_systemTranslation_nonabelian_to_abelian_shadow`, `z5_fin2_shadow_report_descent_fails`, `bouquet_commutator_shadow_collision` | `gate0_nonabelian_frame_curvature_shadow_collisions` | `M03_fcg_z5_swap_shadow_claims_factorsThrough`, `M04_fcg_fold4_shadow_claims_flat_commutator` |
| `simplicial_regge_vs_happy_network_carrier_counts`, `happy_mincut_value_distribution_380`, `heron_hinge_area_values`, `no_uniform_hinge_to_bond_unit_dictionary`, `linear_area_subdivision_invariant`, `sq_area_subdivision_scales_inv_m`, `sq_area_subdivision_defect_formula`, `sq_area_subdivision_defect_pos`, `midpoint_and_barycentric_subdivision_witnesses`, `regge_action_linear_in_holonomy_defect`, `regge_curvature_variation_vs_happy_subregion_variation`, `no_fixed_background_regge_function_matches_all_subregion_cuts`, `regge_presentations_admissible`, `regge_presentation_readout_values`, `regge_to_cut_hex_star_collision_refutes_descent`, `regge_to_cut_pentatope_collisions_refute_descent`, `happy_fixed_background_collision_refutes_descent`, `regge_cut_fin2_report_descent_fails`, `gate0_correspondence_verdict_summary` | `gate0_regge_to_cut_correspondence_and_tfqm_port_replay`, `gate0_checked_arithmetic_and_refusal_paths` | `M05_fcg_linear_subdivision_drops_m_nonzero_hyp`, `M06_fcg_regge_to_cut_hex_claims_deficit_factors` |

## 5. Scoped Verdict for `H_correspondence` & Claim Hygiene Summary

**Scoped Gate 0 Verdict (`H_correspondence`):** **Narrowed / Split (Positive on Coarse Binary Local-Global Obstruction Status; Refuted for Abelian-Shadow Frame Translation and Pure Combinatorial Regge-to-Cut Translation).**

1. **What it supports:** inside Lean 4.33.0 core (`S0_lean_core_host`, zero new terms), `LocalGlobalObstructionSchema` supports positive `SystemTranslation` maps between obstructed systems (`r12 0`, Mermin-Peres, 4-site square gauge) and between gluing controls (`r12`, even Mermin-Peres) while blocking obstructed-to-gluing transport; however, exact finite collision witnesses defeat (i) translating nonabelian `Fin 5` (`13,560 / 14,400` curved pairs) or `V4` `foldTurn4` (`96 / 144` curved pairs) frame curvature through ANY abelian `Int`, `Z/2`, or Stage 5 `H1Class` shadow, and (ii) translating admissible Regge squared-link metric/curvature presentations (`W_6` star wheel and `K_5` pentatope) through pure combinatorial graph-cut presentations `reggeToCutTranslation`, as well as mapping HaPPY boundary cuts through any single fixed-background Regge curvature scalar.
2. **What it does not support:** claiming that QM, gravity, and reasoning are isomorphic across their full algebraic operations; claiming that a richer non-combinatorial weighted or higher-categorical functor cannot preserve additional invariants; or any continuum AdS/CFT, Ryu-Takayanagi, or dynamical Einstein-equation claim.
3. **The narrowest defensible claim:** across `40` Lean 4.33.0 core theorems in `WitnessedDifference.FiniteCorrespondenceGate` (`#print axioms` strictly within `{propext, Quot.sound}`), `4/4` checked rational/integer Rust replay tests in `test_finite_correspondence_gate.rs`, and `6` compiler-rejected Lean source mutations in `test_finite_correspondence_gate_mutations.rs`, the three legs share binary local-vs-global obstruction structure (`DER-14502`), whereas abelian-shadow translations of nonabelian frame curvature and pure graph-cut translations of admissible Regge squared-link presentations both fail `ReportDescent` via explicit finite collision witnesses.
4. **The next test needed:** Wave 1 tracks `Test 1a` (`DER-15000..15002`), `Test 1b` (`DER-15010..15012`), and `Test 2` (`DER-15030..15033`), followed by Wave 2 `Test 3` (`DER-15040..15042`) testing operational HaPPY partner-correction memory `M_partner` against these exact Regge-to-cut collision boundaries.
