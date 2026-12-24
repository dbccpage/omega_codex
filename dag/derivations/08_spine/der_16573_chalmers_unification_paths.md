# DER-16573 to DER-16578: Chalmers Unification Synthesis Mainline Paths 1–5

This note records the mainline derivation nodes `DER-16573` through `DER-16578`, reconstructing the bounded synthesis of GR, SR, QM, and phenomenal-report distinctions from `experiments/chalmers/` into Lean 4.33.0 core (`WitnessedDifference.*`) and exact zero-float Rust kernels (`spine::information::*`, `omega_general_relativity::{metric_hinge_transport, exact_regge::refinement}`).

Every node in this slice holds strictly on its declared `holds_on` terms (`S0_lean_core_host`, plus `ruler_presentation_terms` on `DER-16576`). Downstream open bridge obligations `OWE-10705`, `OWE-10706`, and `OWE-11004` remain `OWED`.

## 1. Derivation Index

| ID | Path | Lean 4.33.0 Core Module | Checked Theorems | Receipt | Terms (`holds_on`) |
|---|---|---|---:|---|---|
| `DER-16573` | Path 2 | [`fm/lean/WitnessedDifference/ValidTimelikeJunction.lean`](../../../lean4/WitnessedDifference/ValidTimelikeJunction.lean) (`WitnessedDifference.ValidTimelikeJunction`) | 25 | [`evidence/lean_receipts/wdp_valid_timelike_junction_verification.json`](evidence/lean_receipts/wdp_valid_timelike_junction_verification.json) | `S0_lean_core_host` (`OWE-01`) |
| `DER-16574` | Path 1 | [`fm/lean/Math/WitnessedDifference/MetricInducedReggeHolonomy.lean`](../../../fm/lean/Math/WitnessedDifference/MetricInducedReggeHolonomy.lean) (`WitnessedDifference.MetricInducedReggeHolonomy`) | 71 | [`evidence/lean_receipts/wdp_metric_induced_regge_holonomy_verification.json`](evidence/lean_receipts/wdp_metric_induced_regge_holonomy_verification.json) | `S0_lean_core_host` (`OWE-01`) |
| `DER-16575` | Paths 3–5 Shared Carrier | [`fm/lean/WitnessedDifference/ChalmersCoreBridge.lean`](../../../lean4/WitnessedDifference/ChalmersCoreBridge.lean) (`WitnessedDifference.ChalmersCoreBridge`) | 8 | [`evidence/lean_receipts/wdp_chalmers_core_bridge_verification.json`](evidence/lean_receipts/wdp_chalmers_core_bridge_verification.json) | `S0_lean_core_host` (`OWE-01`) |
| `DER-16576` | Path 3 | [`fm/lean/WitnessedDifference/CechToHolonomyBridge.lean`](../../../lean4/WitnessedDifference/CechToHolonomyBridge.lean) (`WitnessedDifference.CechToHolonomyBridge`) | 14 | [`evidence/lean_receipts/wdp_cech_to_holonomy_bridge_verification.json`](evidence/lean_receipts/wdp_cech_to_holonomy_bridge_verification.json) | `S0_lean_core_host`, `ruler_presentation_terms` |
| `DER-16577` | Path 4 | [`fm/lean/WitnessedDifference/DyadicEncounterHandover.lean`](../../../lean4/WitnessedDifference/DyadicEncounterHandover.lean) (`WitnessedDifference.DyadicEncounterHandover`) | 8 | [`evidence/lean_receipts/wdp_dyadic_encounter_handover_verification.json`](evidence/lean_receipts/wdp_dyadic_encounter_handover_verification.json) | `S0_lean_core_host` (`OWE-01`) |
| `DER-16578` | Path 5 | [`fm/lean/WitnessedDifference/ReggeRenormalizationGate.lean`](../../../lean4/WitnessedDifference/ReggeRenormalizationGate.lean) (`WitnessedDifference.ReggeRenormalizationGate`) | 3 | [`evidence/lean_receipts/wdp_regge_renormalization_gate_verification.json`](evidence/lean_receipts/wdp_regge_renormalization_gate_verification.json) | `S0_lean_core_host` (`OWE-01`) |

## 2. Node Records (Five-Field Headers & Recorded Countermodels)

### `DER-16573` · `ValidTimelikeJunction` (Path 2)
- **Statement:** Couples `Reasoning.EncounterClocks` timelike `(u, v)` legs (`validTimelike`, `u * v = dt^2 - dx^2 > 0`) with 4-leg interferometer arm junction pairings and `S_3` plaquette connections, establishing unordered leg-bag collapse vs junction readout (`-16` vs `0`), `1,296` vertex-regauging invariances (`4 * p_+ = 2` vs `4`), and obstruction of `SRShadowView` against tidal holonomy (`e` vs `c021`).
- **Source:** [`fm/lean/WitnessedDifference/ValidTimelikeJunction.lean`](../../../lean4/WitnessedDifference/ValidTimelikeJunction.lean), [`code/rust/checks/checks_g07/tests/test_chalmers_path1_path2_mainline.rs`](../../../code/rust/checks/checks_g07/tests/test_chalmers_path1_path2_mainline.rs).
- **Holds on:** `S0_lean_core_host` (`OWE-01`).
- **Recorded countermodels and obstructed inferences:**
  - `q_bag_bare piFlatD = q_bag_bare piFlatB`: unordered leg-bag quotients obstruct recovering `properTimeDiff` (`-16` vs `0`).
  - `projectSR fullShadowTerms piFlatD = projectSR fullShadowTerms piTidalD`: SR-only shadows obstruct recovering `S_3` tidal holonomy or `closedLoopPPlusNum4` (`4` vs `2`).
- **Status:** `DERIVED` (`129` total Lean theorems across `DER-16573`..`DER-16578`; `25` in this module). Does not assert Lorentzian uniqueness or dynamical GR metric solutions.

### `DER-16574` · `MetricInducedReggeHolonomy` (Path 1)
- **Statement:** Derives `So4Q` star-loop holonomy directly from exact Cayley-Menger normal determinants and Schur-complement inner products on Pythagorean `(c, s)` plane rotations, separating `flatMetricLoop` (`inducedHolonomy = So4Q.id`, `inducedPPlusNum4 = 4`) from `curvedMetricLoop` (`(inducedHolonomy curvedMetricLoop).m 2 2 = 277729 / 390625`, `inducedPPlusNum4 curvedMetricLoop = 1336708 / 390625 != 4`) under `MetricSimplexArmLoop.validPyth` and `MetricHingeStar` cyclic shared-face metric compatibility (`sectorsMetricCompatibleB`).
- **Source:** [`fm/lean/Math/WitnessedDifference/MetricInducedReggeHolonomy.lean`](../../../fm/lean/Math/WitnessedDifference/MetricInducedReggeHolonomy.lean), [`code/rust/sciences/physics/relativity/general_relativity/metric_hinge_transport.rs`](../../../code/rust/sciences/physics/relativity/general_relativity/metric_hinge_transport.rs), [`code/rust/sciences/physics/relativity/general_relativity/certified_dihedral.rs`](../../../code/rust/sciences/physics/relativity/general_relativity/certified_dihedral.rs).
- **Holds on:** `S0_lean_core_host` (`OWE-01`).
- **Recorded countermodels and obstructed inferences:**
  - `ungluable_five_asymmetric_sectors_rejected`: five copies of the asymmetric `(1, 25, 20)` sector fail `sectorsMetricCompatibleB` across all `32 = 2^5` cyclic orientation assignments, whereas the four-sector alternating ring `(1, 25)`–`(25, 1)` glues compatibly.
  - `hostileDisconnectedConnLoop`: dropping `validPyth` / `assignedOverride = none` lets a flat metric carry a curved connection override and fake `4 * p_+ != 4`.
  - `flatMisCalibratedClockLoop`: dropping clock-phase calibration (`clockRate = 1`) flips `recombPhase` to `.negOne` and collapses `inducedPPlusNum4` to `0` even with identity holonomy.
  - `curvedFlippedOrientLoop`: flipping star orientation (`[1, -1]`) breaks `starsConsistentB` and `bianchiResidual = 0`, while `det(inducedHolonomy)` collapses curved loops (`det = 1`) to flat loops (`det = 1`).
- **Status:** `DERIVED` (`71` theorems). Extends toward `OWE-10705`, which stays `OWED` for general `3+1D` simplicial metric dynamics.

### `DER-16575` · `ChalmersCoreBridge` (Paths 3–5 Shared Carrier)
- **Statement:** Mainlines `S_3` associativity and `[s01, s12] = c021`, `mRefl` (`9 x 12 = 108` transitions), `PiShadowTerms` commutation with all `1,296` vertex regaugings, bare-shadow zero-leak separation, `PubliclyGrounded` null-lift invariance (`CompatibleNullLift`), and Gate 0 `EnactedCarrierPi x Bool` dark-copy collision witness.
- **Source:** [`fm/lean/WitnessedDifference/ChalmersCoreBridge.lean`](../../../lean4/WitnessedDifference/ChalmersCoreBridge.lean).
- **Holds on:** `S0_lean_core_host` (`OWE-01`).
- **Recorded countermodels and obstructed inferences:**
  - `coreObstructionFin2` (`(piStarFlat, true)` vs `(piStarFlat, false)`): `publicOperationalTracePi` collides across dark-copy boolean values, obstructing any factoring predicate `coreObstructionT`.
  - `core_publicly_grounded_bridge_preserves_null_lifts`: when `c` is `PubliclyGrounded`, `CompatibleNullLift` agrees identically across dark twins.
- **Status:** `DERIVED` (`8` theorems). Models a finite witness carrier; does not claim biological or neuroscientific correlates.

### `DER-16576` · `CechToHolonomyBridge` (Path 3)
- **Statement:** Bridges finite `Z_2` Cech context cohomology (`C5` 5-qubit cycle-graph vs maximally mixed `180`-entry 2-marginal report equality and `5`-context stabilizer separation — unnormalized `32` vs `0`, normalized `1` vs `0` — with non-zero `H^1(C_5; Z/2)` class and classical retraction defect `1`), `CH-07` `19`-sector `mu_4` 12-qubit triangle cocycle (`L1 = 1/4 + (3/4)*sqrt(2)`, `p_succ = 9/16 + (3/16)*sqrt(2) > 5/8 > 1/2`), and `S_3` tidal loop holonomy invariance (`1,296` regaugings, zero `Z_2` homomorphisms detecting `[s01, s12]`, vanishing `AbelianIntShadow` and `AbelianMod2Shadow` on commutators).
- **Source:** [`fm/lean/WitnessedDifference/CechToHolonomyBridge.lean`](../../../lean4/WitnessedDifference/CechToHolonomyBridge.lean), [`code/rust/math/information_theory/information/cech_to_holonomy_bridge.rs`](../../../code/rust/math/information_theory/information/cech_to_holonomy_bridge.rs).
- **Holds on:** `S0_lean_core_host` (`OWE-01`), `ruler_presentation_terms` (`OWE-10707`).
- **Recorded countermodels and obstructed inferences:**
  - `hostile_drop_qmPhaseTerms_collapses_ghz_and_c5`: dropping `qmPhaseTerms` collapses the `4`-player GHZ win score to the classical cap `3/4` (`6/8`) and leaves `c5Report .graph = c5Report .mixed`.
  - `hostile_drop_grHolonomyTerms_collapses_tidal_detector`: dropping `grHolonomyTerms` collapses flat (`4 * p_+ = 4`) and tidal (`4 * p_+ = 2`) loops under `projectGR`.
  - `no_z2_hom_detects_s3_commutator`: every boolean homomorphism `S3 -> Bool` vanishes on `[s01, s12]`.
- **Status:** `DERIVED` (`14` theorems).

### `DER-16577` · `DyadicEncounterHandover` (Path 4)
- **Statement:** Models `16` dyadic encounter trials across two booths under `HandoverSheet` terms and `NoSignalling 2 2 2 2 P`, separating `O_coord` from public unsealed packets (`0/16`) while descending cleanly on `q_sealed` (`16/16`), enforcing a finite alphabet lower bound `k >= 4` (`2` bits) via `fin_injective_le`, and establishing `O_stalk` non-descent under the `64`-state `Prop. 2` dark-copy lift (`withDark`).
- **Task, comparison class, and cost measure for the `2`-bit lower bound:**
  - **Task:** recover `coordCodeInt canonicalSheet canonicalSheet` across all `16` `DyadicState` trials on `canonicalSheet` given `q_pub` plus an extra message `extra : Fin 16 -> Fin k`.
  - **Comparison class:** deterministic decoders `g : PublicHandoverView -> Fin k -> Int` paired with finite symbol functions `extra : Fin 16 -> Fin k`.
  - **Cost measure:** finite extra alphabet cardinality `k` (`k >= 4`, i.e., `2` bits).
- **Source:** [`fm/lean/WitnessedDifference/DyadicEncounterHandover.lean`](../../../lean4/WitnessedDifference/DyadicEncounterHandover.lean), [`code/rust/math/information_theory/information/dyadic_encounter_handover.rs`](../../../code/rust/math/information_theory/information/dyadic_encounter_handover.rs).
- **Holds on:** `S0_lean_core_host` (`OWE-01`).
- **Recorded countermodels and obstructed inferences (5 hostile finite mimics):**
  - `hostile_drop_survives_nt_bijection` (`F-01`): `deceptiveRedGreenCandidate` satisfies `AllNullQuantified` while breaking `SurvivesNTBijection` under red/green swap on the first coordinate.
  - `hostile_drop_all_null_quantified`: dropping `AllNullQuantified` lets a candidate match `r` on `.bot1`.
  - `hostile_drop_shared_sheet_terms`: mismatched `HandoverSheet` (`canonicalSheet != mismatchedSheet`) collapses `O_coord` to `(false, none, none)`.
  - `hostile_drop_no_signalling`: `sigTable` passes naive dummy projections while violating `checkNoSignalling 2 2 2 2`.
  - `hostile_drop_verdict_certificate_dark_twin`: `withDark` (`false, true` vs `true, true`) leaves `q_sealed` and `O_coord` identical while splitting `O_stalk`.
- **Status:** `DERIVED` (`8` theorems). Does not discharge `OWE-11004` globally.

### `DER-16578` · `ReggeRenormalizationGate` (Path 5)
- **Statement:** Bridges `M6_regge_renorm_uv_regulator` (`CurvatureRefinement` dyadic `4^(-n)` contraction vs irregular `4^n` blow-up), `BoxSubdivision` exact `8`-child volume scaling (`8 * volumeDenominator nBox = volumeDenominator (nBox + 1)`), finite `ReggeSqLinkPres` obstructions (`totalAreaSq` and `declaredDeficitFullTurn` failing `FactorsThrough reggeToCutTranslation`), and Gate 0 bare-shadow erasure under `F-02`, backed in Rust by `freudenthal_refine_16` volume conservation and coplanar degenerate refusal.
- **Source:** [`fm/lean/WitnessedDifference/ReggeRenormalizationGate.lean`](../../../lean4/WitnessedDifference/ReggeRenormalizationGate.lean), [`code/rust/math/information_theory/information/regge_renormalization_gate.rs`](../../../code/rust/math/information_theory/information/regge_renormalization_gate.rs), [`code/rust/sciences/physics/relativity/general_relativity/exact_regge/refinement.rs`](../../../code/rust/sciences/physics/relativity/general_relativity/exact_regge/refinement.rs).
- **Holds on:** `S0_lean_core_host` (`OWE-01`).
- **Recorded countermodels and obstructed inferences:**
  - `hostile_drop_shape_regularity_refinement_dichotomy`: non-regular torus caps (`4 * N^4 / 3` blow-up), Schwarz lanterns (`N_sl / 4` area excess), and off-balance hemispheres obstruct continuum convergence claims when shape regularity is dropped.
  - `hostile_drop_triSqLinks_and_f02_shadow_gate`: dropping `TriSqLinks` or full shadow terms collapses area/deficit distinctions and erases gravitational readouts (`none`).
- **Status:** `DERIVED` (`3` theorems). Extends toward `OWE-10706`, which stays `OWED`.

## 3. Claim Hygiene Summary

1. **What it supports:** Constructive Lean 4.33.0 core theorems (`129` total across `DER-16573`..`DER-16578`, axioms strictly within `{propext, Quot.sound}`), exact zero-float Rust kernels (`omega_codex_kernels`, `omega_general_relativity`, `checks_g07`), and `13` single-statement Lean mutations (`checks_g09`) under declared `holds_on` terms (`S0_lean_core_host`, plus `ruler_presentation_terms` on `DER-16576`).
2. **What it does not support:** Continuum Einstein field recovery (`OWE-10705`, `OWE-10706`), physical Lorentzian uniqueness, empirical QM laboratory predictions, or ontological resolution of phenomenological gaps (`OWE-11004`).
3. **Narrowest defensible claim:** On the declared finite models and exact rational/combinatorial witness carriers in `WitnessedDifference.*` and `omega_codex_kernels`, dropping any of the separated `Terms` flags collapses the corresponding observer distinction as exhibited by concrete countermodels.
4. **Next test needed:** Replay `validate_derivation_dag`, `test_lean_receipts`, `checks_g03`/`g04`/`g05`/`g07`, and `OMEGA_TEST_LEAN_MUTATIONS=1 cargo test -p checks_g09 --test test_chalmers_mainline_mutations` after final census updates.
