# Five Omega Codex Unification Paths Across GR, SR, QM, Mind, and Mainline Graduation

**AuthorityEffect:** None.  
**Scope:** Design specifications for five downstream Omega Codex unification and graduation routes extending [`paper.md`](../paper.md), [`paper_claim_ledger.md`](../paper_claim_ledger.md), [`ChalmersCore.lean`](../lean4/ChalmersCore.lean), [`ManyShadowsUnifiedCarrier.lean`](../lean4/ManyShadowsUnifiedCarrier.lean), [`QualiaThreeWayVerdict.lean`](../lean4/QualiaThreeWayVerdict.lean), and [`ClosedInterferometerRegge.lean`](../lean4/ClosedInterferometerRegge.lean).  
**Terms:** Every path holds only on declared **terms** (`Terms`, `supplies_terms`, `holds_on`) verified by typed `Receipt` records; no path closes an `OPEN_BRIDGE` or executes a live trial (`0` live trials). All Lean targets require `0` custom axioms (`0 sorry`, `0 Classical.choice`, axioms in `{propext, Quot.sound}`).

---

## Executive Overview

Wave-3A/3B established the **5-row `N2` anti-collapse matrix** (`DER-15009`) over `Chalmers.Core.EnactedCarrierPi`, `PiShadowTerms`, and `FirstPersonEncounterTerms`, exposing five downstream boundaries:
(1) `ClosedInterferometerLoop` stipulates `conn` and `recombPhase` instead of inducing them from simplicial metric geometry (`SD-08D`);
(2) `valid_timelike_sr_factors` isolates `srWitnessB.holdLeg.validTimelike = false` (`F-18` / `LA-02`);
(3) `FiniteProjection.lean` (`C_5`), `GhzBellSeparation.lean` (`CH-07` 12-qubit 19-sector triangle), and `ClosedInterferometerRegge.lean` (`S_3`) lack one Čech-to-holonomy cochain complex;
(4) dyadic `M-ORB-PAD` booths (`DER-16571`) need a joint two-observer handover law reconciling `S_A = S_B`, `SurvivesNTBijection` (`F-01`), `NoSignalling`, and `Prop. 2` (`U_A × U_B × Bool²`); and
(5) `ChalmersCore.lean` remains outside mainline Lake/Rust (`M6`), while `SD-08C` (`OWE-10706`, `16 < 18`) lacks UV regulator + shape-regularity `Terms`.

| Path | Target Bridge / Gap | Carrier & Quotient `q` | Observable `O` | Mainline Lean Target | Mainline Rust Target |
| --- | --- | --- | --- | --- | --- |
| **1. Metric-Induced Connection** | Narrows [`SD-08D`](../paper_claim_ledger.md#sd-08d) | `MetricSimplexArmLoop`; `eraseMetricHinges` | `(inducedHolonomy, inducedPPlusNum4)` | `WitnessedDifference/MetricInducedReggeHolonomy.lean` | `omega_general_relativity`, `engine_quantum_physics`, `checks_g06` |
| **2. ValidTimelike Junction** | Replaces `srWitnessB` (`F-18`) | `ValidTimelikePi`; `q_bag_bare` | `(properTimeDiff, armJunctionUV, holonomy, 4*p_+)` | `WitnessedDifference/ValidTimelikeJunction.lean` | `checks_g07`, `omega_codex_kernels` |
| **3. Čech-to-Holonomy Bridge** | Unifies `PI-02C/03A`, `CH-07`, `SD-08B` | `(U, F_loc, c_patch)`; `q_patch_marginal` | `([c_C5], [eta_12q], [K_GR])` | `WitnessedDifference/{CechContextCohomology,SimplicialCochainComplexSlice,NonabelianCurvatureShadow}.lean` | `engine_sheaf_theory`, `engine_quantum_physics`, `omega_codex_kernels`, `checks_g07` |
| **4. Dyadic Encounter Handover** | Narrows `CH-11`, `UM-07`, `SD-08A`, `OWE-11004` | `DyadicState` + `(S_A, S_B, P)`; `q_pub`, `q_sealed` | `(O_coord, O_stalk)` | `WitnessedDifference/DyadicEncounterHandover.lean` | `omega_codex_kernels`, `checks_g07`, `checks_g09` |
| **5. `M6` & Renormalization Gate** | Closes `M6`; narrows `OWE-10706` (`SD-08C`) | `EnactedCarrierPi + ReggeRefinementState`; `coarseProject` | `E_bare`, `(δ/A*)²`, `E_reg` | `WitnessedDifference/{ChalmersCoreBridge,ReggeRenormalizationGate}.lean` | `omega_codex_kernels`, `omega_general_relativity`, `checks_g02/03/07/09` |

---

## 1. Path 1 — Metric-Induced Spin/Frame Connection on Multi-Simplex Regge Loops

1. **Target Obstruction / Open Bridge:** Narrows [`SD-08D`](../paper_claim_ledger.md#sd-08d) (`OPEN_BRIDGE`). Replaces stipulated `conn : PlaquetteConnection` and `recombPhase : PhaseMu4` in [`ClosedInterferometerRegge.lean`](../lean4/ClosedInterferometerRegge.lean) (`SD-08B`) with rational discrete parallel transport and proper-time phase induced from squared edge lengths on a multi-4-simplex Regge disk, preserving Bianchi `d_2 ∘ d_1 = 0` mod `im B^T` ([`SD-06B`](../paper_claim_ledger.md#sd-06b)), `OWE-10704`, `OWE-10705`, and keeping [`SD-08C`](../paper_claim_ledger.md#sd-08c) (`OWE-10706`) open.
2. **Formal Carrier & `Terms`:** *Carrier:* `MetricSimplexArmLoop` (4-simplex disk `K`, shared `lSq : Edge K → Rat` satisfying `CayleyMengerSchlafli` Pythagorean/volume checks, timelike arms `dtau² = dt² - dx² > 0`, and boundary `MetricHingeStar` with `≥ 2` non-commuting hinge planes / 6-sector star). *Quotient:* `q := eraseMetricHinges`, preserving arm `(dt, dx)` spans and incidence while dropping interior `lSq` and `clockRate`. *Observable:* `O := (inducedHolonomy lSq, inducedPPlusNum4 lSq clockRate)`, where `MetricHingeTransport` derives rational `(cos θ, sin θ)` pairs via Schur/Gram normal projection (`So4` dihedral transport) and `recombPhase := PhaseMu4.ofQuarterTurns (properTimeDiff * clockRate)`. *`holds_on`:* `S0_lean_core_host`, `simplicial_metric_edge_terms` (`IMG-08`), `lorentzian_interval_terms` (`OWE-10600`), `pythagorean_normal_rotation_terms`, `hinge_orientation_gluing_terms`, `clock_phase_calibration_terms`.
3. **Implemented Mainline Theorem (`0` custom axioms; `{propext, Quot.sound}`):**
```lean
theorem metric_induced_loop_sep :
    flatMetricLoop.validPyth ∧ curvedMetricLoop.validPyth ∧
    eraseMetricHinges flatMetricLoop = eraseMetricHinges curvedMetricLoop ∧
    inducedHolonomy flatMetricLoop = So4Q.id ∧ inducedHolonomy curvedMetricLoop ≠ So4Q.id ∧
    inducedPPlusNum4 flatMetricLoop = 4 ∧ inducedPPlusNum4 curvedMetricLoop ≠ 4 ∧
    (∀ g : VertexFrameGauge, stabilizesE2 g.baseFrame →
      inducedPPlusNum4 (curvedMetricLoop.regauge g) = inducedPPlusNum4 curvedMetricLoop) ∧
    flatMetricLoop.bianchiResidual = 0 ∧ curvedMetricLoop.bianchiResidual = 0 ∧
    ¬ ∃ f : CoarseMetricView → So4Q,
        f (eraseMetricHinges flatMetricLoop) = So4Q.id ∧
        f (eraseMetricHinges curvedMetricLoop) = inducedHolonomy curvedMetricLoop
```
4. **Hostile Finite Mimic:** Drop `lSq`/`pythagorean_normal_rotation_terms` → `srLegsWithGrConnLoop` mimics `4 * p_+ = 2` via disconnected `conn`. Drop `clock_phase_calibration_terms` → `srFlatPhasePosILoop` (`posI`, `K = .e`) mimics `4 * p_+ = 2` on a flat disk. Drop `hinge_orientation_gluing_terms` → `six_sector_transport` swaps `W`/`W^T` or projects via `signS3`/trace, collapsing `c021` to `0` or `4`.
5. **Lower-Bound / Separation Triple:** *task:* separate flat (`= .id`) vs curved (`≠ .id`) loops modulo vertex regaugings via metric transport; *class:* maps via `eraseMetricHinges` or `Hom(G, A)`; *score:* `0/1` stripped/abelian vs `1/1` via `MetricHingeTransport` (`≥ 2` non-commuting planes / 6-sector star).
6. **Falsification Criterion:** Zero-deficit Pythagorean `MetricHingeStar` with `inducedHolonomy ≠ .id`; curved star flattening under `regauge`; `d_2 ∘ d_1 ≠ 0` mod `im B^T`; or `So4::try_new` vs `CayleyMengerSchlafli` `P_{ij}` mismatch.
7. **Mainline Promotion Route:** *Lean:* new `fm/lean/Math/WitnessedDifference/MetricInducedReggeHolonomy.lean` over `WitnessedDifference/{CayleyMengerSchlafli,FiniteGravityObstructions,DiscreteGaussBonnet}.lean` (`DER-15010/15011, 12710, 53`) and `GroupPlaquetteHolonomy.lean` (`DER-197`). *Rust:* `omega_general_relativity` (`metric_hinge_transport.rs`, `exact_regge/connection.rs`, `regge_deficit_holonomy.rs`), `engine_quantum_physics` (`metric_return.rs`), `checks_g06` (`regge_rational_turn.rs`). *DAG:* `OWE-01 -> DER-53 -> DER-55 -> {DER-12710, DER-14701, DER-15011} -> IMG-08`.

---

## 2. Path 2 — Strictly `ValidTimelikePi` Worldline-Junction Obstruction (`DER-16570` + `S_3`)

1. **Target Obstruction / Open Bridge:** Replaces diagnostic `srWitnessB` (`holdLeg := ⟨65, -25, 52⟩`, `validTimelike = false`) exposed in Wave-3A (`F-18` / `LA-02` / [`valid_timelike_sr_factors`](../lean4/ManyShadowsUnifiedCarrier.lean)) across [`UM-06A`](../paper_claim_ledger.md#um-06a), [`GR-02`](../paper_claim_ledger.md#gr-02) (`DER-16570`), and [`SD-08B`](../paper_claim_ledger.md#sd-08b), keeping [`SD-08D`](../paper_claim_ledger.md#sd-08d) open.
2. **Formal Carrier & `Terms`:** *Carrier:* `ValidTimelikePi` (`EnactedCarrierPi` with `legsValidB = true ∧ closesB = true`): `piFlatD` (`[(65,39,52),(65,-39,52)]` vs `[(65,-25,60),(65,25,60)]`, `dtauDiff = -16`, `u*v = 5746`, `K = .e`, `4*p_+ = 4`), `piFlatB` (same leg bag re-paired `[(65,39,52),(65,25,60)]` per arm, `dtauDiff = 0`, `u*v = 3250`, `K = .e`, `4*p_+ = 4`), `piTidalD` (`piFlatD` legs, `K = .c021`, `4*p_+ = 2`), paired with `DER-16570` twins `[(5,0,5)]×2` vs `[(5,3,4),(5,-3,4)]` (`(10, 10)`, `u*v` `25` vs `16`). *Quotient:* `q := q_bag_bare` (unordered `(dt, |dx|, dtau)` bag + `(10, 10)`). *Observable:* `O := (properTimeDiff, armJunctionUV, conn.holonomy, closedLoopPPlusNum4)`. *`holds_on`:* `S0_lean_core_host`, `lorentzian_interval_terms` (`OWE-10600`), `arm_junction_order_terms`, `ClockUnit` (`OWE-11003`), `grHolonomyTerms`.
3. **Candidate Lean 4 Theorem (`0` custom axioms; `{propext, Quot.sound}`):**
```lean
theorem valid_timelike_junction_sep :
    ValidTimelikePi piFlatD ∧ ValidTimelikePi piFlatB ∧ ValidTimelikePi piTidalD ∧
    q_bag_bare piFlatD = q_bag_bare piFlatB ∧ q_bag_bare piFlatD = q_bag_bare piTidalD ∧
    (¬ ∃ f : UnorderedLegBag → Int, f (q_bag_bare piFlatD) = -16 ∧ f (q_bag_bare piFlatB) = 0) ∧
    (¬ ∃ g : SRShadowView → S3, g (projectSR fullShadowTerms piFlatD) = .e ∧ g (projectSR fullShadowTerms piTidalD) = .c021)
```
4. **Hostile Finite Mimic:** Drop `arm_junction_order_terms` / `u*v` → `q_bag_bare` collides `-16` vs `0` and `twiceMean = 20` collides home (`10`) vs traveler (`8`). Drop `grHolonomyTerms` → `projectSR fullShadowTerms` collides `.e` (`4*p_+ = 4`) vs `.c021` (`4*p_+ = 2`).
5. **Lower-Bound / Separation Triple:** *task:* jointly recover `(properTimeDiff, closedLoopPPlusNum4)` on `{piFlatD, piFlatB, piTidalD}`; *class:* maps of `q_bag_bare` alone or `projectSR fullShadowTerms` alone; *score:* `0/3` marginal vs `3/3` joint.
6. **Falsification Criterion:** Equal-bag `ValidTimelikePi` loops separated by `q_bag_bare` alone; any leg failing `dtau² + dx² = dt²` (`dtau > 0`); or timelike `S_3` coboundary giving `4*p_+ ≠ 4` at `.one`.
7. **Mainline Promotion Route:** *Lean:* [`EncounterClocks.lean`](../../../lean4/Reasoning/EncounterClocks.lean) (`DER-16570`), `WitnessedDifference/{RationalLorentzBoost,RationalBoostGroup}.lean` (`DER-9708/12600`) -> new `fm/lean/WitnessedDifference/ValidTimelikeJunction.lean`. *Rust:* `checks_g07` (`test_relativity_{stage7,m6_m7}.rs`), `omega_codex_kernels` (`relativity_stage7.rs`). *DAG:* `OWE-01 -> DER-13003 -> DER-16570 (OWE-11003) + {DER-9708, DER-12600, DER-14700} -> DER-14701`.

---

## 3. Path 3 — Multi-Patch Čech-to-Holonomy Cohomological Bridge (`C_5` + `CH-07` 12-Qubit → Curvature Cocycle)

1. **Target Obstruction / Open Bridge:** Unifies [`PI-02C`](../paper_claim_ledger.md#pi-02c)/[`PI-03A`](../paper_claim_ledger.md#pi-03a) ([`FiniteProjection.lean`](../sources/qm_path_integral_projection/lean4/FiniteProjection.lean)), [`CH-07`](../paper_claim_ledger.md#ch-07) (`12`-qubit `19`-sector clock triangle in `unified_ghz_bell_probe.py`), and [`SD-08B`](../paper_claim_ledger.md#sd-08b) ([`ClosedInterferometerRegge.lean`](../lean4/ClosedInterferometerRegge.lean)) under `DER-14501..14503`, enforcing [`N2`](../paper_claim_ledger.md#um-05) (`DER-15009`) while keeping `SD-08A/C/D` open.
2. **Formal Carrier & `Terms`:** *Carrier:* Graded cover `(U, F_loc, c_patch)`: `C_5` (`5` two-site patches + `X^{⊗ 5}` context: `180` `q_{≤ 2}` entries = `I_{32}/32`, Bell `B ≤ 4 < 6`, `[c_{C5}] ≠ 0 ∈ H¹(U; ℤ/2)`); `CH-07` cover `{U_A, U_B, U_C}` (`19` sectors, `D_A = diag(1, i)`, `μ_4` cocycle: `H_0` vs `H_π` at `(9 + 3√2)/16` vs `1/2` 2-lab and `5/8` 1-copy); `ClosedInterferometerLoop` / `GridBoard S_3` (`[e]` vs `[c021]`). *Quotient:* `q := q_patch_marginal` (`q_{≤ 2}`, 2-lab partial trace, `signS3`/`eraseConnection`). *Observable:* `O := ([c_{C5}], [η_{12q}], [K_{GR}])` in `LocalGlobalObstructionSchema`. *`holds_on`:* `S0_lean_core_host`, `qmPhaseTerms`, `grHolonomyTerms`, `N2` anti-collapse `Terms` (`DER-15009`).
3. **Candidate Lean 4 Theorem (`0` custom axioms; `{propext, Quot.sound}`):**
```lean
theorem cech_to_holonomy_bridge :
    FiniteProjection.report .graph = FiniteProjection.report .mixed ∧
    (¬ ∃ f : FiniteProjection.Report → Int, ∀ s, f (FiniteProjection.report s) = FiniteProjection.stabilizer 0 s) ∧
    classZ2 c5ParitySys c5Target ≠ zeroClassZ2 c5ParitySys ∧
    (∀ g : VertexGauge, (grTidalPlaquetteLoop.regauge g).conn.holonomy ≠ .e ∧
      signS3 (grTidalPlaquetteLoop.regauge g).conn.holonomy = false) ∧
    ¬ ∃ phi : S3 → Bool, IsZ2Hom phi ∧ phi (commS3 .s01 .s12) = true
```
4. **Hostile Finite Mimic:** Drop `qmPhaseTerms` → `q_{≤ 2}` collapses `C_5` to `I_{32}/32` and 2-lab traces collapse `H_0/H_π` to `≤ 1/2`. Drop `grHolonomyTerms` → `signS3`/abelian `H¹` collapses `c021` to `4*p_+ = 4` (`N2`).
5. **Lower-Bound / Separation Triple:** *task:* separate `(C_5, CH-07 H_π, grTidalPlaquetteLoop)` from `(I_{32}/32, H_0, srBoostDiamondLoop)`; *class:* `q_{≤ 2}` / 2-lab marginals and `Hom(S_3, ℤ/2)`; *score:* `0/3` stripped/abelian vs `3/3` joint (`B_Q = 6 > 4`, `(9 + 3√2)/16 > 1/2`, `4*p_+ = 2 ≠ 4`).
6. **Falsification Criterion:** `f(q_{≤ 2})` predicting `K_j`; 2-lab POVM `> 1/2` (`19`-sector `> (9 + 3√2)/16`) on `H_0/H_π`; or abelian `S_3 → A` detecting `c021`.
7. **Mainline Promotion Route:** *Lean:* re-house `FiniteProjection.lean` (`Std -> Init`), `GhzBellSeparation.lean`, `ClosedInterferometerRegge.lean` into `WitnessedDifference/{CechContextCohomology,LocalGlobalObstructionSchema,SimplicialCochainComplexSlice,NonabelianCurvatureShadow,FiniteCorrespondenceGate}.lean` (`DER-14501/14502/14503/14701/15009`). *Rust:* `engine_sheaf_theory` (`cech.rs`), `engine_quantum_physics` (`holonomy_interference.rs`), `omega_codex_kernels` (`{cohomology_stage5,quantum_stage6}.rs`), `checks_g07` (`test_{cohomology_stage5,quantum_stage6,finite_correspondence_gate}.rs`). *DAG:* `OWE-01 -> DER-116 + DER-52 -> DER-14501 -> {DER-14502, DER-14503, DER-14603} + DER-197 + DER-14701 -> DER-15009 -> {IMG-01, IMG-07}`.

---

## 4. Path 4 — Dyadic Interacting `FirstPersonEncounterTerms` Composition Under `Prop. 2` (`DER-16571`)

1. **Target Obstruction / Open Bridge:** Narrows [`CH-11`](../paper_claim_ledger.md#ch-11), [`UM-07`](../paper_claim_ledger.md#um-07), [`SD-08A`](../paper_claim_ledger.md#sd-08a) (`OPEN_BRIDGE`), and `OWE-11004` (`DER-16571`), separating intersubjective two-booth handover (`M-ORB-PAD`, [`QP-02`](../paper_claim_ledger.md#qp-02), [`QP-03`](../paper_claim_ledger.md#qp-03)) from private stalk acquaintance under `SurvivesNTBijection` (`F-01`), `NoSignalling`, and `Prop. 2` (`U_A × U_B × Bool²`).
2. **Formal Carrier & `Terms`:** *Carrier:* `DyadicState := (EnactedCarrierPi × Account × FirstPersonEncounterTerms)² × Bool²`, sheets `S_A, S_B : HandoverSheet`, box `P : Nat⁴ → Int`. *Quotient:* `q_pub st := (publicOperationalTracePi fullShadowTerms pi_A, publicOperationalTracePi fullShadowTerms pi_B, S_A == S_B, ballotD, P)`; `q_sealed st := (q_pub st, acc_A.answer, acc_B.answer)`. *Observable:* `O_coord st := (S_A == S_B, attribution S_A.sp S_A.ev acc_A, attribution S_B.sp S_B.ev acc_B)`; `O_stalk st := (enc_A.closesStalk pi_A && e_A, enc_B.closesStalk pi_B && e_B)`. *`holds_on`:* `S0_lean_core_host`, `NoSignalling 2 2 2 2 P` (`DER-12611`), `Cov(r_A, r_B | h, b) = 0` (`AB-PHYS-13`), `SurvivesNTBijection` (`F-01`), `AllNullQuantified` on `(V_0A × V_B) ∪ (V_A × V_0B)` (`AB-PHEN-16`), `DER-16571` seal/readback, `S_A = S_B` (`supplies_terms`), `QualiaVerdictCertificate` ([`CH-12`](../paper_claim_ledger.md#ch-12)).
3. **Candidate Lean 4 Theorem (`0` custom axioms; `{propext, Quot.sound}`):**
```lean
theorem dyadic_handover_coord_vs_stalk
    (c : ConstitutiveBridgeCandidate (EnactedCarrierPi × EnactedCarrierPi) (Qualia4 × Qualia4) Bool)
    (S_A S_B : HandoverSheet) (P : Nat → Nat → Nat → Nat → Int)
    (hNS : NoSignalling 2 2 2 2 P) (hS : S_A = S_B) (hNT : SurvivesNTBijection c ∧ AllNullQuantified c) :
    (∀ f : PublicHandoverView → Option Bool × Option Bool,
      ∃ st, O_coord S_A S_B st ≠ (true, (f (q_pub S_A S_B st)).1, (f (q_pub S_A S_B st)).2)) ∧
    Descends (q_sealed_fin16 S_A S_B) (O_coord_int S_A S_B) ∧
    (∀ st eA eB, q_sealed S_A S_B (withDark st eA eB) = q_sealed S_A S_B (withDark st false false)) ∧
    ¬ FactorsThrough (q_sealed S_A S_B) O_stalk
```
4. **Hostile Finite Mimic:** Drop `SurvivesNTBijection` (`F-01`) → `deceptiveRedGreenCandidate × forkAPassingCandidate` (`s(.red,.red)=true, s(.green,.red)=false`) passes `AllNullQuantified`. Drop `AllNullQuantified` (`AB-PHEN-16`) → `designatedNullOnlyCandidate` checks `(.bot0,.bot0)`, matching `(.bot1,.red)`. Drop `S_A = S_B` → `D = SAME` (`51/100`), `attribution = none`. Drop `NoSignalling` → `sigTable` (`a = y`) leaks `y` (`0/4 -> 4/4`, `AB-WAVE2-07`). Drop `QualiaVerdictCertificate` → `darkOnlyExtension × forkALitExtension` (`508/1,554`) hides `(false, true)` behind `q_sealed`.
5. **Lower-Bound / Separation Triple:** *task:* separate `16` dyadic `(pulse_i, sealedAnswer_i)` rows sharing `(cue, latch, tally)` across `(A, B)` and `(e_A, e_B)` from public sheets; *class:* `PublicHandoverView → (Option Bool)²` vs `S_A = S_B` sealed appends vs `U_A × U_B`-factored `Prop. 2`; *cost / score:* `0/16` public vs `16/16` coordination at `2` sealed bits (`fin_injective_le`: `b ≥ 2`), with `0/4` `(e_A, e_B)` recovery from `O_coord`.
6. **Falsification Criterion:** `U_A × U_B`-factored `q_sealed → Bool²` recovering `(e_A, e_B)` without constitutive `Terms`; input-isolated `M-ORB-PAD` breaking `Cov = 0` or `NoSignalling`; or `S_A = S_B` `QualiaVerdictCertificate` breaking Fork A/B/C exclusion.
7. **Mainline Promotion Route:** *Lean:* new `fm/lean/WitnessedDifference/DyadicEncounterHandover.lean` (`lakefile.toml`) importing `Reasoning.{EncounterTestimony,ReportDescent}`, `WitnessedDifference.{ResidueRefinement,NoSignallingCore,ChalmersCoreBridge}`. *Rust:* `omega_codex_kernels::spine::information::dyadic_encounter_handover` (`no_signalling_core.rs`, `report_descent.rs`), `checks_g07` (`test_dyadic_encounter_handover.rs`), `checks_g09`. *DAG:* `OWE-01 -> DER-13002 -> {DER-13004, DER-15022} -> DER-16571 -> OWE-11004 + DER-12611 + DER-14502 -> DER-16572` (`CH-11`/`UM-07`/`SD-08A` open).

---

## 5. Path 5 — Mainline `M6` Graduation & Renormalization-Step Correspondence Gate (`OWE-10706` + `DER-15009` + `DER-13002`)

1. **Target Obstruction / Open Bridge:** Closes Milestone `M6` graduation and narrows `OWE-10706` ([`SD-08C`](../paper_claim_ledger.md#sd-08c)) via UV regulator + shape-regularity `Terms` lifting the `16 < 18` sub-triangulation obstruction across [`FiniteCorrespondenceGate.lean`](../../../lean4/WitnessedDifference/FiniteCorrespondenceGate.lean) (`DER-15009`) and [`ReportDescent.lean`](../../../lean4/Reasoning/ReportDescent.lean) (`DER-13002`), keeping `OWE-46` and continuum `SD-08C` open.
2. **Formal Carrier & `Terms`:** *Carrier:* Bridged `EnactedCarrierPi` + `ReggeRefinementState := PlaquetteRefinement × PlaquetteConnection × PhaseMu4 × ReggeSqLinkPres` (`m = 4` quad, `m = 16` Freudenthal in `exact_regge::refinement`). *Quotient:* `coarseProject R := (loopDefect, turnClass32, cutSkeleton, linearAreaSum)`. *Observable:* `E_bare R := fineCurvatureEnergy R` (`∑ δ_f²`), `(δ/A*)²` (`CurvatureRefinement`), `E_reg terms R := E_bare R + terms R`. *`holds_on`:* `S0_lean_core_host`, `LinearAreaConservation` (`DER-16207`, `DER-15009`), `RefinementBianchi` (`d_1(d_0 φ) = 0`), non-factoring `RegulatorTerms` (`terms R_A - terms R_B = 2`), shape regularity (`t.admissible`, `sin θ_f ≥ c_0 > 0`, `DER-15012`).
3. **Candidate Lean 4 Theorem (`0` custom axioms; `{propext, Quot.sound}`):**
```lean
theorem m6_renorm_uv_regulator (R_A R_B : ReggeRefinementState)
    (hC : coarseProject R_A = coarseProject R_B) (hB : RefinementBianchi R_A ∧ RefinementBianchi R_B)
    (hW : E_bare R_A = 16 ∧ E_bare R_B = 18) :
    ¬ FactorsThrough ⟨coarseProject⟩ E_bare ∧ ¬ Descends (coarseFin2 R_A R_B) (bareFin2 R_A R_B) ∧
    (∀ terms : ReggeRefinementState → Int, E_reg terms R_A = E_reg terms R_B ↔ terms R_A = 2 + terms R_B) ∧
    (∀ f : CoarseState → Int, E_reg (fun r => f (coarseProject r)) R_A ≠ E_reg (fun r => f (coarseProject r)) R_B) ∧
    Nonempty (translationCompleteSystem coreObstructionT coreObstructionReadout).ObstructionWitness
```
4. **Hostile Finite Mimic:** Drop `RegulatorTerms` → `refinementRA` (`[8,8,8,8]`, `(2,2,2,2)`) vs `refinementRB` (`[4,8,12,8]`, `(3,1,2,2)`) share `coarseProject = (8, 8)` and `RefinementBianchi` yet split `16 < 18` (`1/64 < 9/512`, `AB-SD-08`). Drop shape-regularity `Terms` → `torus_cap_apex_curvature_blowup` (`h = 1/N`) gives `(δ/A*)² = 4 N⁴ / 3`, and `schwarzLantern_area_ge_quarter_N` (`N ≥ 64`) gives `≥ N/2` excess at zero deficit sum. Drop `TriSqLinks` → `flatHexStarRegge` (`9/8`) vs `curvedRightHexStarRegge` (`3/2`) collide on `W_6` `[3,4,5,4,3]`. Drop `F-02` `projectGR` gating → `bareShadowTerms` leaks `dtau`/`recombPhase`.
5. **Lower-Bound / Separation Triple:** *task:* equate fine curvature energy across `(R_A, R_B)` sharing `coarseProject = (8, 8)` + `RefinementBianchi` and bound `(δ/A*)²` under `N`-subdivision; *class:* `f ∘ coarseProject` vs `RegulatorTerms` (`Δterms = 2`), unconstrained vs shape-regular (`sin θ ≥ 1/12`); *cost / score:* `≥ 2` ticks² (`0` coarse maps) vs `0` via `2`-tick `regulatorWitness`; `O(N⁴)` blowup and `≥ N/8` excess vs `[1/(4N), 6/N]` at `sin θ ≥ 1/12`.
6. **Falsification Criterion:** `f ∘ coarseProject` equating `E_reg R_A = E_reg R_B`; `sqAreaSubdivisionDefect = 0` at `m > 1` (`A ≠ 0`); hemisphere `> 6/N` or `torusCap` bounded; or `ChalmersCore` graduation adding `Classical.choice`/`sorryAx`/`f64` drift in `check_unified_package.py --verify-history`.
7. **Mainline Promotion Route:** *Lean:* `ChalmersCore.lean` -> `WitnessedDifference.ChalmersCoreBridge` + `WitnessedDifference.ReggeRenormalizationGate` (`lakefile.toml`), importing `FiniteCorrespondenceGate`, `CurvatureRefinement`, `BoxSubdivision`, `LocalGlobalObstructionSchema`, `Reasoning.ReportDescent`. *Rust:* `omega_codex_kernels::spine::information::regge_renormalization_gate`, `omega_general_relativity::exact_regge::refinement::freudenthal_refine_16` (`BigRational`), `checks_g07` (`test_{finite_correspondence_gate,regge_renormalization_gate}.rs`), `checks_g09`, `checks_g02` (`check_primitive_difference`), `checks_g03` (`validate_derivation_dag`). *DAG:* `OWE-01 + DER-12700 + DER-16207 -> OWE-10706 -> OWE-46` + `DER-13002 + DER-14502 + DER-14701 + DER-12801 -> DER-15009 + DER-15012 -> DER-16573` (`SD-08C`/`OWE-46` open).

---

## 6. Sequencing & Four-Point Claim Hygiene Summary

**Recommended Order:** **Path 2** (`ValidTimelikeJunction.lean`) → **Path 1** (`MetricInducedReggeHolonomy.lean`) → **Path 3** (Čech-to-holonomy bridge) → **Path 4** (`DyadicEncounterHandover.lean`) → **Path 5** (`ChalmersCoreBridge` + `ReggeRenormalizationGate`).

1. **What this specification supports:** Five typed, finite-kernel Omega Codex unification and mainline promotion paths grounded in existing `lean4/`, `code/rust/`, `dag/derivation_dag.json`, and `experiments/chalmers/` modules, each with explicit `Terms`, `0`-axiom Lean target signatures, hostile finite mimics, `(task, class, cost/score)` triples, and falsifiers.
2. **What this specification does not support:** `OWE-10707` remains open so `DER-16576` stays `DERIVED_CONDITIONALLY`; continuum `SD-08C`/`OWE-46`, constitutive zombie exclusion (`CH-11`/`UM-07`/`SD-08A`), and live empirical trials (`CH-01`, `QP-03`, `SD-04B`, `GR-08`, `0` live trials) stay open outside the implemented finite mainline Paths 1–5 (`DER-16573`..`DER-16578`).
3. **The narrowest defensible claim:** Paths 1–5 identify the exact structural interfaces, dropped-term mimics, and verified mainline dependency cones implemented across `lean4/WitnessedDifference/*`, `code/rust/`, and `dag/derivation_dag.json` (`DER-16573`..`DER-16578`) without violating `N2` (`DER-15009`) or Claim Hygiene / `Terms` discipline.
4. **The next test needed:** Keep `check_unified_package.py --verify-history`, the six `check_primitive_difference --verify-receipt` Lean receipt checks, and the `checks_g07`/`checks_g09` mainline Rust and mutation suites passing after any mainline or governance integration update, while tracking `OWE-10707` and `OWE-46` as open bridge obligations.
