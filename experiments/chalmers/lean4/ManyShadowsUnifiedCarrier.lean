import Init
import ChalmersCore

/-!
# ManyShadowsUnifiedCarrier: Unified Enacted Carrier `Π` & Four-Shadow Projection Obstructions (`UM-06A`)

Standalone Lean 4.33.0 module (`import Init`, `import ChalmersCore`, zero `Classical.choice`,
zero unproved axioms, all public theorems strictly within `{propext, Quot.sound}`).

Works directly over `Chalmers.Core.EnactedCarrierPi` and `Chalmers.Core.PiShadowTerms` without
redefining `EnactedCarrierPi` locally, consolidating verified Wave-2 `M3` certificates:
1. Concrete simultaneous 4-shadow inhabitation (`pi_concrete_inhabited_and_well_typed`) and
   shared local-to-global obstruction (`four_shadows_share_local_global_obstruction`,
   `obstructions_use_stripped_local_projections`) across `projectQM`, `projectSR`, `projectGR`,
   and `projectMind` on `Chalmers.Core.LocalGlobalObstructionSchema`.
2. Cross-shadow non-interference (`mind_locus_write_preserves_qm_nosignaling`,
   `local_frame_regauging_preserves_qm_visibility_and_mind_trace`,
   `ghz_and_reflective_separation_coexist_on_pi`, and
   `disjoint_causal_swap_commutes_across_all_shadows`).
3. Mainline `N2` (`FiniteCorrespondenceGate`) surgical `PiShadowTerms` erasure non-recovery
   (`drop_qm_phase_collapses_to_local_ceiling`,
   `drop_sr_causal_collapses_proper_time_asymmetry`,
   `erase_gr_connection_loses_holonomy_and_readout_recovery` keeping `SD-08D` open,
   `drop_mind_locus_write_collapses_freshness_retention`, and
   `n2_no_terms_free_all_shadow_isomorphism`).
4. Direct Lean closure of PR #517 Gap 3 on `EnactedCarrierPi × Bool`
   (`pi_kraus_product_lift_preserves_all_branch_weights`,
   `pi_kraus_factors_iff_full_selective_trace_invariant`,
   `pi_kraus_event_factors_iff_event_invariant`, and
   `pi_kraus_example_factors_and_leak_controls`), keeping `UM-06` (Qualia stalk/acquaintance),
   `UM-07`, `CH-11`, `SD-08A`, `SD-08C`, and `SD-08D` open.
-/

set_option autoImplicit false

open Chalmers.Core

namespace Chalmers.ManyShadowsUnifiedCarrier

-- ============================================================================
-- 1. Concrete 4-Shadow Inhabitation & Shared `LocalGlobalObstructionSchema`
-- ============================================================================

/-- Single-shadow stripped `Terms` profiles isolating each shadow's external `Terms` bit. -/
def qmStrippedTerms : PiShadowTerms := { fullShadowTerms with qmPhaseTerms := false }
def srStrippedTerms : PiShadowTerms := { fullShadowTerms with srCausalTerms := false }
def grStrippedTerms : PiShadowTerms := { fullShadowTerms with grHolonomyTerms := false }
def mindStrippedTerms : PiShadowTerms := { fullShadowTerms with mindLocusTerms := false }

/-- Paired carriers agreeing on stripped local reports while differing on global shadow targets. -/
def qmWitnessB : EnactedCarrierPi :=
  { piStarFlat with qmGhzQuantumNum8 := ⟨6, 0⟩ }

/-- An unchecked record with the same coordinates and an inconsistent stored hold-leg duration
(`holdLeg := ⟨65, -25, 52⟩` has `52^2 + (-25)^2 = 3329 ≠ 4225 = 65^2`, so `validTimelike = false`).
As certified by `valid_timelike_sr_factors` below, `srObstruction` holds specifically on
unvalidated stored records lacking `ValidTimelikePi`. -/
def srWitnessB : EnactedCarrierPi :=
  { piStarFlat with holdLeg := ⟨65, -25, 52⟩ }

def phaseWitnessB : EnactedCarrierPi :=
  { piStarFlat with recombPhase := .pNegI }

def ValidTimelikePi (pi : EnactedCarrierPi) : Prop :=
  pi.splitLeg.validTimelike = true ∧
  pi.upperTravelLeg.validTimelike = true ∧
  pi.holdLeg.validTimelike = true ∧
  pi.lowerRecombLeg.validTimelike = true

def mindWitnessB : EnactedCarrierPi :=
  { piStarFlat with
      locusAStamp := false
      carriedTouch := false
      reflState := ⟨.inverted, .direct⟩ }

def isFaultZMode : ReflMode → Bool
  | .faultZ => true
  | _ => false

theorem pi_concrete_inhabited_and_well_typed :
    QSqrt2.ltBool ⟨6, 0⟩ (projectQM fullShadowTerms piStarFlat).activeWinNum8 = true ∧
    piStarFlat.splitLeg.validTimelike = true ∧
    piStarFlat.upperTravelLeg.validTimelike = true ∧
    piStarFlat.holdLeg.validTimelike = true ∧
    piStarFlat.lowerRecombLeg.validTimelike = true ∧
    (projectSR fullShadowTerms piStarFlat).properTimeDiff = some (-16) ∧
    ((projectGR fullShadowTerms piStarFlat).assignedHolonomy = some S3.e ∧
      (projectGR fullShadowTerms piStarFlat).detectorPPlusNum4 = some 4) ∧
    ((projectGR fullShadowTerms piStarTidal).assignedHolonomy = some S3.c021 ∧
      (projectGR fullShadowTerms piStarTidal).detectorPPlusNum4 = some 2) ∧
    (projectMind fullShadowTerms piStarFlat).activeTag = ReflMode.faultZ ∧
    (projectMind bareShadowTerms piStarFlat).activeTag = ReflMode.direct :=
  ⟨by decide, by decide, by decide, by decide, by decide, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

def qmObstruction :
    LocalGlobalObstructionSchema EnactedCarrierPi QMShadowView QSqrt2 where
  localProj := projectQM qmStrippedTerms
  globalTarget := fun c => (projectQM fullShadowTerms c).activeWinNum8
  witnessA := piStarFlat
  witnessB := qmWitnessB
  localAgree := rfl
  targetDiffer := fun h => absurd (congrArg QSqrt2.b h) (by decide)

def srObstruction :
    LocalGlobalObstructionSchema EnactedCarrierPi SRShadowView Int where
  localProj := projectSR srStrippedTerms
  globalTarget := fun c => (projectSR fullShadowTerms c).properTimeDiff.getD 0
  witnessA := piStarFlat
  witnessB := srWitnessB
  localAgree := rfl
  targetDiffer := fun h => absurd h (by decide)

def grObstruction :
    LocalGlobalObstructionSchema EnactedCarrierPi GRShadowView (S3 × Int) where
  localProj := projectGR grStrippedTerms
  globalTarget := fun c =>
    ((projectGR fullShadowTerms c).assignedHolonomy.getD S3.e,
     (projectGR fullShadowTerms c).detectorPPlusNum4.getD 0)
  witnessA := piStarFlat
  witnessB := piStarTidal
  localAgree := rfl
  targetDiffer := fun h => absurd (congrArg Prod.snd h) (by decide)

def mindObstruction :
    LocalGlobalObstructionSchema EnactedCarrierPi MindShadowView (ReflMode × Bool × Bool) where
  localProj := projectMind mindStrippedTerms
  globalTarget := fun c =>
    ((projectMind fullShadowTerms c).activeTag,
     (projectMind fullShadowTerms c).locusAStamp.getD false,
     (projectMind fullShadowTerms c).carriedTouch.getD false)
  witnessA := piStarFlat
  witnessB := mindWitnessB
  localAgree := rfl
  targetDiffer := fun h =>
    absurd (congrArg (fun t : ReflMode × Bool × Bool => isFaultZMode t.1) h) (by decide)

theorem four_shadows_share_local_global_obstruction :
    Nonempty (LocalGlobalObstructionSchema EnactedCarrierPi QMShadowView QSqrt2) ∧
    Nonempty (LocalGlobalObstructionSchema EnactedCarrierPi SRShadowView Int) ∧
    Nonempty (LocalGlobalObstructionSchema EnactedCarrierPi GRShadowView (S3 × Int)) ∧
    Nonempty (LocalGlobalObstructionSchema EnactedCarrierPi MindShadowView (ReflMode × Bool × Bool)) ∧
    ¬ FactorsThrough qmObstruction.localProj qmObstruction.globalTarget ∧
    ¬ FactorsThrough srObstruction.localProj srObstruction.globalTarget ∧
    ¬ FactorsThrough grObstruction.localProj grObstruction.globalTarget ∧
    ¬ FactorsThrough mindObstruction.localProj mindObstruction.globalTarget := by
  refine ⟨⟨qmObstruction⟩, ⟨srObstruction⟩, ⟨grObstruction⟩, ⟨mindObstruction⟩, ?_, ?_, ?_, ?_⟩
  · exact ((core_schema_fiber_constancy_iff qmObstruction.localProj qmObstruction.globalTarget).2
      qmObstruction rfl rfl).1
  · exact ((core_schema_fiber_constancy_iff srObstruction.localProj srObstruction.globalTarget).2
      srObstruction rfl rfl).1
  · exact ((core_schema_fiber_constancy_iff grObstruction.localProj grObstruction.globalTarget).2
      grObstruction rfl rfl).1
  · exact ((core_schema_fiber_constancy_iff mindObstruction.localProj mindObstruction.globalTarget).2
      mindObstruction rfl rfl).1

theorem obstructions_use_stripped_local_projections :
    qmObstruction.localProj = projectQM ⟨false, true, true, true⟩ ∧
    srObstruction.localProj = projectSR ⟨true, false, true, true⟩ ∧
    grObstruction.localProj = projectGR ⟨true, true, false, true⟩ ∧
    mindObstruction.localProj = projectMind ⟨true, true, true, false⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 2. Cross-Shadow Non-Interference & Disjoint Causal-Swap Commutation
-- ============================================================================

def locusBStep (pi : EnactedCarrierPi) (newStampB : Bool) : EnactedCarrierPi :=
  { pi with locusBStamp := newStampB }

theorem mind_locus_write_preserves_qm_nosignaling
    (terms : PiShadowTerms) (pi : EnactedCarrierPi) (st : Bool) (inp : ReflInput) :
    projectQM terms (pi.mindLocalStep st inp) = projectQM terms pi ∧
    (projectQM terms (pi.mindLocalStep st inp)).locusBMarginal =
      (projectQM terms pi).locusBMarginal ∧
    projectSR terms (pi.mindLocalStep st inp) = projectSR terms pi ∧
    projectGR terms (pi.mindLocalStep st inp) = projectGR terms pi :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem local_frame_regauging_preserves_qm_visibility_and_mind_trace
    (terms : PiShadowTerms) (pi : EnactedCarrierPi) (g : VertexGauge) :
    (pi.regauge g).closedLoopPPlusNum4 = pi.closedLoopPPlusNum4 ∧
    projectQM terms (pi.regauge g) = projectQM terms pi ∧
    projectMind terms (pi.regauge g) = projectMind terms pi ∧
    projectSR terms (pi.regauge g) = projectSR terms pi := by
  have hcore := core_enacted_carrier_pi_shadow_commutation_and_erasure.2.1 terms pi g
  exact ⟨hcore.2.2, hcore.1, hcore.2.1, rfl⟩

theorem ghz_and_reflective_separation_coexist_on_pi :
    QSqrt2.ltBool ⟨6, 0⟩ (projectQM fullShadowTerms piStarFlat).activeWinNum8 = true ∧
    (projectMind fullShadowTerms piStarFlat).activeTag = .faultZ ∧
    (projectMind bareShadowTerms piStarFlat).activeTag = .direct ∧
    (piStarFlat.mindLocalStep false .selfAudit).reflState.selfTag = .faultZ :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem disjoint_causal_swap_commutes_across_all_shadows
    (terms : PiShadowTerms) (pi : EnactedCarrierPi)
    (stA stB : Bool) (inp : ReflInput) (g : VertexGauge) :
    (pi.mindLocalStep stA inp).regauge g = (pi.regauge g).mindLocalStep stA inp ∧
    locusBStep (pi.mindLocalStep stA inp) stB = (locusBStep pi stB).mindLocalStep stA inp ∧
    (locusBStep pi stB).regauge g = locusBStep (pi.regauge g) stB ∧
    projectQM terms (locusBStep (pi.mindLocalStep stA inp) stB) = projectQM terms pi ∧
    projectSR terms (locusBStep (pi.mindLocalStep stA inp) stB) = projectSR terms pi ∧
    projectGR terms (locusBStep (pi.mindLocalStep stA inp) stB) = projectGR terms pi ∧
    projectMind terms (locusBStep pi stB) = projectMind terms pi :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 3. `N2` (`FiniteCorrespondenceGate`) Surgical `PiShadowTerms` Erasure
-- ============================================================================

theorem drop_qm_phase_collapses_to_local_ceiling (pi : EnactedCarrierPi) :
    (projectQM qmStrippedTerms pi).activeWinNum8 = pi.qmGhzClassicalCap8 ∧
    (projectQM qmStrippedTerms pi).recombPhase = none ∧
    QSqrt2.leBool (projectQM qmStrippedTerms piStarFlat).activeWinNum8 ⟨6, 0⟩ = true ∧
    ¬ ∃ f : QMShadowView → QSqrt2,
        ∀ p : EnactedCarrierPi, f (projectQM qmStrippedTerms p) = p.qmGhzQuantumNum8 := by
  refine ⟨rfl, rfl, by decide, ?_⟩
  rintro ⟨f, hf⟩
  have hs : projectQM qmStrippedTerms piStarFlat = projectQM qmStrippedTerms qmWitnessB := rfl
  have hq : piStarFlat.qmGhzQuantumNum8 = qmWitnessB.qmGhzQuantumNum8 :=
    (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf qmWitnessB))
  exact absurd (congrArg QSqrt2.b hq) (by decide)

theorem drop_sr_causal_collapses_proper_time_asymmetry (pi : EnactedCarrierPi) :
    (projectSR srStrippedTerms pi).properTimeDiff = none ∧
    projectSR srStrippedTerms piStarFlat = projectSR srStrippedTerms srWitnessB ∧
    piStarFlat.properTimeDiff = -16 ∧
    srWitnessB.properTimeDiff = -8 ∧
    srWitnessB.holdLeg.validTimelike = false ∧
    ¬ ∃ f : SRShadowView → Int,
        ∀ p : EnactedCarrierPi, f (projectSR srStrippedTerms p) = p.properTimeDiff := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  rintro ⟨f, hf⟩
  have hs : projectSR srStrippedTerms piStarFlat = projectSR srStrippedTerms srWitnessB := rfl
  have hp : piStarFlat.properTimeDiff = srWitnessB.properTimeDiff :=
    (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf srWitnessB))
  exact absurd hp (by decide)

theorem erase_gr_connection_loses_holonomy_and_readout_recovery :
    piStarFlat.closedLoopPPlusNum4 = 4 ∧
    piStarTidal.closedLoopPPlusNum4 = 2 ∧
    piStarFlat.conn.holonomy = S3.e ∧
    piStarTidal.conn.holonomy = S3.c021 ∧
    eraseCarrierConnection piStarFlat = eraseCarrierConnection piStarTidal ∧
    projectGR grStrippedTerms piStarFlat = projectGR grStrippedTerms piStarTidal ∧
    (¬ ∃ f : GRShadowView → S3,
        ∀ p : EnactedCarrierPi, f (projectGR grStrippedTerms p) = p.conn.holonomy) ∧
    (¬ ∃ g : GRShadowView → Int,
        ∀ p : EnactedCarrierPi, g (projectGR grStrippedTerms p) = p.closedLoopPPlusNum4) := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, rfl, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hs : projectGR grStrippedTerms piStarFlat = projectGR grStrippedTerms piStarTidal := rfl
    have hh : piStarFlat.conn.holonomy = piStarTidal.conn.holonomy :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf piStarTidal))
    exact absurd hh (by decide)
  · rintro ⟨g, hg⟩
    have hs : projectGR grStrippedTerms piStarFlat = projectGR grStrippedTerms piStarTidal := rfl
    have hp : piStarFlat.closedLoopPPlusNum4 = piStarTidal.closedLoopPPlusNum4 :=
      (hg piStarFlat).symm.trans ((congrArg g hs).trans (hg piStarTidal))
    exact absurd hp (by decide)

private theorem valid_timelike_sq_and_pos (l : LorentzLeg) (hl : l.validTimelike = true) :
    l.dtau * l.dtau + l.dx * l.dx = l.dt * l.dt ∧ 0 < l.dtau := by
  unfold LorentzLeg.validTimelike at hl
  have h12 := (Bool.and_eq_true _ _).mp hl
  have h1 := (Bool.and_eq_true _ _).mp h12.1
  exact ⟨eq_of_beq h1.1, of_decide_eq_true h1.2⟩

private theorem valid_timelike_leg_dtau_eq (a b : LorentzLeg)
    (hdt : a.dt = b.dt) (hdx : a.dx = b.dx)
    (ha : a.validTimelike = true) (hb : b.validTimelike = true) :
    a.dtau = b.dtau := by
  have ⟨hsqA, hposA⟩ := valid_timelike_sq_and_pos a ha
  have ⟨hsqB, hposB⟩ := valid_timelike_sq_and_pos b hb
  rw [hdt, hdx] at hsqA
  have hsq : a.dtau * a.dtau = b.dtau * b.dtau := by omega
  have hfac : (a.dtau - b.dtau) * (a.dtau + b.dtau) = 0 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b.dtau a.dtau, hsq]
    omega
  rcases Int.mul_eq_zero.mp hfac with hsub | hsum
  · omega
  · omega

/-- Scope boundary (`LA-02` / `F-18`): on `ValidTimelikePi` records (all 4 Minkowski legs
timelike-certified), `projectSR srStrippedTerms` already determines `properTimeDiff`; hence
`srObstruction` and `drop_sr_causal_collapses_proper_time_asymmetry` rely on unvalidated
stored records (`srWitnessB.holdLeg.validTimelike = false`). -/
theorem valid_timelike_sr_factors (a b : EnactedCarrierPi)
    (ha : ValidTimelikePi a) (hb : ValidTimelikePi b)
    (hproj : projectSR srStrippedTerms a = projectSR srStrippedTerms b) :
    a.properTimeDiff = b.properTimeDiff := by
  have hsp : (projectSR srStrippedTerms a).coordSpans =
      (projectSR srStrippedTerms b).coordSpans :=
    congrArg SRShadowView.coordSpans hproj
  have hs : a.splitLeg.dtau = b.splitLeg.dtau :=
    valid_timelike_leg_dtau_eq a.splitLeg b.splitLeg
      (congrArg (fun x => x.1.1) hsp) (congrArg (fun x => x.1.2) hsp) ha.1 hb.1
  have hu : a.upperTravelLeg.dtau = b.upperTravelLeg.dtau :=
    valid_timelike_leg_dtau_eq a.upperTravelLeg b.upperTravelLeg
      (congrArg (fun x => x.2.1.1) hsp) (congrArg (fun x => x.2.1.2) hsp) ha.2.1 hb.2.1
  have hh : a.holdLeg.dtau = b.holdLeg.dtau :=
    valid_timelike_leg_dtau_eq a.holdLeg b.holdLeg
      (congrArg (fun x => x.2.2.1.1) hsp) (congrArg (fun x => x.2.2.1.2) hsp) ha.2.2.1 hb.2.2.1
  have hl : a.lowerRecombLeg.dtau = b.lowerRecombLeg.dtau :=
    valid_timelike_leg_dtau_eq a.lowerRecombLeg b.lowerRecombLeg
      (congrArg (fun x => x.2.2.2.1) hsp) (congrArg (fun x => x.2.2.2.2) hsp) ha.2.2.2 hb.2.2.2
  unfold EnactedCarrierPi.properTimeDiff
  rw [hs, hu, hh, hl]

theorem drop_mind_locus_write_collapses_freshness_retention (pi : EnactedCarrierPi) :
    (projectMind mindStrippedTerms pi).activeTag = pi.announcedCmd ∧
    (projectMind mindStrippedTerms pi).locusAStamp = none ∧
    (projectMind mindStrippedTerms pi).carriedTouch = none ∧
    projectMind mindStrippedTerms piStarFlat = projectMind mindStrippedTerms mindWitnessB ∧
    (¬ ∃ f : MindShadowView → Bool,
        ∀ p : EnactedCarrierPi, f (projectMind mindStrippedTerms p) = p.locusAStamp) ∧
    (¬ ∃ f : MindShadowView → Bool,
        ∀ p : EnactedCarrierPi, f (projectMind mindStrippedTerms p) = p.carriedTouch) ∧
    (¬ ∃ f : MindShadowView → ReflMode,
        ∀ p : EnactedCarrierPi, f (projectMind mindStrippedTerms p) = p.reflState.rho) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hs : projectMind mindStrippedTerms piStarFlat = projectMind mindStrippedTerms mindWitnessB := rfl
    have hb : piStarFlat.locusAStamp = mindWitnessB.locusAStamp :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf mindWitnessB))
    exact absurd hb (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectMind mindStrippedTerms piStarFlat = projectMind mindStrippedTerms mindWitnessB := rfl
    have hb : piStarFlat.carriedTouch = mindWitnessB.carriedTouch :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf mindWitnessB))
    exact absurd hb (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectMind mindStrippedTerms piStarFlat = projectMind mindStrippedTerms mindWitnessB := rfl
    have hr : piStarFlat.reflState.rho = mindWitnessB.reflState.rho :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf mindWitnessB))
    exact absurd hr (by decide)

theorem n2_no_terms_free_all_shadow_isomorphism :
    (¬ ∃ f : QMShadowView → QSqrt2,
        ∀ p : EnactedCarrierPi, f (projectQM bareShadowTerms p) = p.qmGhzQuantumNum8) ∧
    (¬ ∃ f : SRShadowView → Int,
        ∀ p : EnactedCarrierPi, f (projectSR bareShadowTerms p) = p.properTimeDiff) ∧
    (¬ ∃ f : GRShadowView → S3,
        ∀ p : EnactedCarrierPi, f (projectGR bareShadowTerms p) = p.conn.holonomy) ∧
    (¬ ∃ g : GRShadowView → Int,
        ∀ p : EnactedCarrierPi, g (projectGR bareShadowTerms p) = p.closedLoopPPlusNum4) ∧
    (¬ ∃ f : MindShadowView → Bool,
        ∀ p : EnactedCarrierPi, f (projectMind bareShadowTerms p) = p.locusAStamp) ∧
    (¬ ∃ f : MindShadowView → Bool,
        ∀ p : EnactedCarrierPi, f (projectMind bareShadowTerms p) = p.carriedTouch) ∧
    (¬ ∃ f : MindShadowView → ReflMode,
        ∀ p : EnactedCarrierPi, f (projectMind bareShadowTerms p) = p.reflState.rho) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hs : projectQM bareShadowTerms piStarFlat = projectQM bareShadowTerms qmWitnessB := rfl
    have hq : piStarFlat.qmGhzQuantumNum8 = qmWitnessB.qmGhzQuantumNum8 :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf qmWitnessB))
    exact absurd (congrArg QSqrt2.b hq) (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectSR bareShadowTerms piStarFlat = projectSR bareShadowTerms srWitnessB := rfl
    have hp : piStarFlat.properTimeDiff = srWitnessB.properTimeDiff :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf srWitnessB))
    exact absurd hp (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectGR bareShadowTerms piStarFlat = projectGR bareShadowTerms piStarTidal := rfl
    have hh : piStarFlat.conn.holonomy = piStarTidal.conn.holonomy :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf piStarTidal))
    exact absurd hh (by decide)
  · rintro ⟨g, hg⟩
    have hs : projectGR bareShadowTerms piStarFlat = projectGR bareShadowTerms piStarTidal := rfl
    have hp : piStarFlat.closedLoopPPlusNum4 = piStarTidal.closedLoopPPlusNum4 :=
      (hg piStarFlat).symm.trans ((congrArg g hs).trans (hg piStarTidal))
    exact absurd hp (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectMind bareShadowTerms piStarFlat = projectMind bareShadowTerms mindWitnessB := rfl
    have hb : piStarFlat.locusAStamp = mindWitnessB.locusAStamp :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf mindWitnessB))
    exact absurd hb (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectMind bareShadowTerms piStarFlat = projectMind bareShadowTerms mindWitnessB := rfl
    have hb : piStarFlat.carriedTouch = mindWitnessB.carriedTouch :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf mindWitnessB))
    exact absurd hb (by decide)
  · rintro ⟨f, hf⟩
    have hs : projectMind bareShadowTerms piStarFlat = projectMind bareShadowTerms mindWitnessB := rfl
    have hr : piStarFlat.reflState.rho = mindWitnessB.reflState.rho :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf mindWitnessB))
    exact absurd hr (by decide)

/-- `F-02` certification: under `bareShadowTerms` (`qmPhaseTerms = false, srCausalTerms = false,
grHolonomyTerms = false, mindLocusTerms = false`), `projectGR` erases `erasedLoop`,
`assignedHolonomy`, and `detectorPPlusNum4` (`none`), so the full 4-shadow `publicOperationalTracePi`
leaks zero SR (`dtau` / `properTimeDiff`), QM (`qmGhzQuantumNum8` / `recombPhase`), GR
(`conn.holonomy` / `closedLoopPPlusNum4`), or Mind (`locusAStamp` / `carriedTouch` / `reflState.rho`)
fields across all witness pairs. -/
theorem bare_shadow_terms_full_trace_zero_leak (pi : EnactedCarrierPi) :
    (projectGR bareShadowTerms pi).erasedLoop = none ∧
    (projectGR bareShadowTerms pi).assignedHolonomy = none ∧
    (projectGR bareShadowTerms pi).detectorPPlusNum4 = none ∧
    (projectQM bareShadowTerms pi).recombPhase = none ∧
    (projectSR bareShadowTerms pi).properTimeDiff = none ∧
    (projectMind bareShadowTerms pi).locusAStamp = none ∧
    (projectMind bareShadowTerms pi).carriedTouch = none ∧
    publicOperationalTracePi bareShadowTerms piStarFlat =
      publicOperationalTracePi bareShadowTerms qmWitnessB ∧
    publicOperationalTracePi bareShadowTerms piStarFlat =
      publicOperationalTracePi bareShadowTerms phaseWitnessB ∧
    publicOperationalTracePi bareShadowTerms piStarFlat =
      publicOperationalTracePi bareShadowTerms srWitnessB ∧
    publicOperationalTracePi bareShadowTerms piStarFlat =
      publicOperationalTracePi bareShadowTerms piStarTidal ∧
    publicOperationalTracePi bareShadowTerms piStarFlat =
      publicOperationalTracePi bareShadowTerms mindWitnessB ∧
    (¬ ∃ f : PublicOperationalTracePi → PhaseMu4,
        ∀ p : EnactedCarrierPi, f (publicOperationalTracePi bareShadowTerms p) = p.recombPhase) ∧
    (¬ ∃ f : PublicOperationalTracePi → Int,
        ∀ p : EnactedCarrierPi, f (publicOperationalTracePi bareShadowTerms p) = p.properTimeDiff) ∧
    (¬ ∃ f : PublicOperationalTracePi → S3,
        ∀ p : EnactedCarrierPi, f (publicOperationalTracePi bareShadowTerms p) = p.conn.holonomy) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have hs : publicOperationalTracePi bareShadowTerms piStarFlat =
        publicOperationalTracePi bareShadowTerms phaseWitnessB := rfl
    have hp : piStarFlat.recombPhase = phaseWitnessB.recombPhase :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf phaseWitnessB))
    exact absurd hp (by decide)
  · rintro ⟨f, hf⟩
    have hs : publicOperationalTracePi bareShadowTerms piStarFlat =
        publicOperationalTracePi bareShadowTerms srWitnessB := rfl
    have hp : piStarFlat.properTimeDiff = srWitnessB.properTimeDiff :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf srWitnessB))
    exact absurd hp (by decide)
  · rintro ⟨f, hf⟩
    have hs : publicOperationalTracePi bareShadowTerms piStarFlat =
        publicOperationalTracePi bareShadowTerms piStarTidal := rfl
    have hh : piStarFlat.conn.holonomy = piStarTidal.conn.holonomy :=
      (hf piStarFlat).symm.trans ((congrArg f hs).trans (hf piStarTidal))
    exact absurd hh (by decide)

/-- Row 5 of the `N2` anti-collapse matrix (`FirstPersonEncounterTerms`): dropping
`sealedAccountConfirmed` (`closedEncounterTerms` vs `publicOnlyEncounterTerms`) preserves
`publicTrace` identically while collapsing `enactedStalkPresent` (`true` vs `false`). -/
theorem drop_encounter_terms_collapses_qualia_stalk :
    (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).publicTrace =
      (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).publicTrace ∧
    (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent = true ∧
    (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).enactedStalkPresent = false ∧
    ¬ ∃ f : PublicOperationalTracePi → Bool,
        f (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).publicTrace =
          (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent ∧
        f (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).publicTrace =
          (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).enactedStalkPresent := by
  refine ⟨rfl, by decide, by decide, ?_⟩
  rintro ⟨f, hA, hB⟩
  have heq : (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).publicTrace =
      (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).publicTrace := rfl
  have htf : (true : Bool) = false := hA.symm.trans ((congrArg f heq).trans hB)
  cases htf

/-- All 5 rows of the `N2` anti-collapse matrix (`qmPhaseTerms`, `srCausalTerms`,
`grHolonomyTerms`, `mindLocusTerms`, and `FirstPersonEncounterTerms`) certified together. -/
theorem n2_five_row_anti_collapse_matrix :
    (¬ ∃ f : QMShadowView → QSqrt2,
        ∀ p : EnactedCarrierPi, f (projectQM qmStrippedTerms p) = p.qmGhzQuantumNum8) ∧
    (¬ ∃ f : SRShadowView → Int,
        ∀ p : EnactedCarrierPi, f (projectSR srStrippedTerms p) = p.properTimeDiff) ∧
    (¬ ∃ f : GRShadowView → S3,
        ∀ p : EnactedCarrierPi, f (projectGR grStrippedTerms p) = p.conn.holonomy) ∧
    (¬ ∃ f : MindShadowView → ReflMode,
        ∀ p : EnactedCarrierPi, f (projectMind mindStrippedTerms p) = p.reflState.rho) ∧
    (¬ ∃ f : PublicOperationalTracePi → Bool,
        f (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).publicTrace =
          (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent ∧
        f (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).publicTrace =
          (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).enactedStalkPresent) :=
  ⟨(drop_qm_phase_collapses_to_local_ceiling piStarFlat).2.2.2,
   (drop_sr_causal_collapses_proper_time_asymmetry piStarFlat).2.2.2.2.2,
   erase_gr_connection_loses_holonomy_and_readout_recovery.2.2.2.2.2.2.1,
   (drop_mind_locus_write_collapses_freshness_retention piStarFlat).2.2.2.2.2.2,
   drop_encounter_terms_collapses_qualia_stalk.2.2.2⟩

-- ============================================================================
-- 4. Selective Kraus Instrument Lift on `EnactedCarrierPi × Bool` (PR #517 Gap 3)
-- ============================================================================

abbrev PiInstrument (I O : Type) : Type :=
  I → EnactedCarrierPi × Bool → Dist (O × (EnactedCarrierPi × Bool))

abbrev PiBaseInstrument (I O : Type) : Type :=
  I → EnactedCarrierPi → Dist (O × EnactedCarrierPi)

def piSelectiveTrace {I O : Type} (K : PiInstrument I O)
    (i : I) (x : EnactedCarrierPi × Bool) : Dist (O × EnactedCarrierPi) :=
  mapDist (fun y => (y.1, y.2.1)) (K i x)

def PiFactors {I O : Type} (K : PiInstrument I O) : Prop :=
  ∃ k : PiBaseInstrument I O, ∀ i x, piSelectiveTrace K i x = k i x.1

def PiFullTraceInvariant {I O : Type} (K : PiInstrument I O) : Prop :=
  ∀ i pi, piSelectiveTrace K i (pi, true) = piSelectiveTrace K i (pi, false)

def PiEventFactors {I O : Type} (K : PiInstrument I O) : Prop :=
  ∃ k : PiBaseInstrument I O, ∀ i x e,
    eventWeight e (piSelectiveTrace K i x) = eventWeight e (k i x.1)

private def markedKernel {I O : Type} (K : PiInstrument I O)
    (i : I) (x : (O × EnactedCarrierPi) × Bool) :
    Dist ((O × EnactedCarrierPi) × Bool) :=
  mapDist (fun y => ((y.1, y.2.1), y.2.2)) (K i (x.1.2, x.2))

private def markedBase {I O : Type} (k : PiBaseInstrument I O)
    (i : I) (x : O × EnactedCarrierPi) : Dist (O × EnactedCarrierPi) :=
  k i x.2

def piKrausRun {I O : Type} (K : PiInstrument I O)
    (p : AdaptiveProtocol I O) (initial : O) (x : EnactedCarrierPi × Bool) : Dist (List O) :=
  runKernel (markedKernel K) (liftReadout Prod.fst) p ((initial, x.1), x.2)

private theorem mapDist_comp {A B C : Type} (f : A → B) (g : B → C) (d : Dist A) :
    mapDist g (mapDist f d) = mapDist (fun a => g (f a)) d := by
  induction d with
  | nil => rfl
  | cons xw rest ih =>
      cases xw with
      | mk a n =>
          change (g (f a), n) :: mapDist g (mapDist f rest) =
            (g (f a), n) :: mapDist (fun a => g (f a)) rest
          rw [ih]

private theorem bindDist_project {A B : Type}
    (d : Dist (A × Bool)) (e : Dist A)
    (f : A × Bool → Dist B) (g : A → Dist B)
    (hd : mapDist Prod.fst d = e) (hf : ∀ x, f x = g x.1) :
    bindDist d f = bindDist e g := by
  subst e
  induction d with
  | nil => rfl
  | cons xw rest ih =>
      cases xw with
      | mk x n =>
          change scaleDist n (f x) ++ bindDist rest f =
            scaleDist n (g x.1) ++ bindDist (mapDist Prod.fst rest) g
          rw [hf x, ih]

private theorem runKernel_project {A I O : Type}
    (K : I → A × Bool → Dist (A × Bool)) (k : I → A → Dist A)
    (r : A → O) (hk : ∀ i x, mapDist Prod.fst (K i x) = k i x.1) :
    ∀ (p : AdaptiveProtocol I O) (x : A × Bool),
      runKernel K (liftReadout r) p x = runKernel k r p x.1
  | .halt, _ => rfl
  | .act i next, x => by
      simp only [runKernel, liftReadout]
      apply bindDist_project (K i x) (k i x.1) _ _ (hk i x)
      intro y
      rw [runKernel_project K k r hk (next (r y.1)) y]

theorem pi_kraus_product_lift_preserves_all_branch_weights {I O : Type}
    (K : PiInstrument I O) (h : PiFactors K)
    (p : AdaptiveProtocol I O) (initial : O) (pi : EnactedCarrierPi) :
    piKrausRun K p initial (pi, true) = piKrausRun K p initial (pi, false) ∧
    ∀ pred : List O → Bool,
      eventWeight pred (piKrausRun K p initial (pi, true)) =
        eventWeight pred (piKrausRun K p initial (pi, false)) := by
  cases h with
  | intro k hk =>
      have hm : ∀ i x, mapDist Prod.fst (markedKernel K i x) = markedBase k i x.1 := by
        intro i x
        unfold markedKernel
        rw [mapDist_comp]
        exact hk i (x.1.2, x.2)
      have htrue := runKernel_project (markedKernel K) (markedBase k) Prod.fst hm p ((initial, pi), true)
      have hfalse := runKernel_project (markedKernel K) (markedBase k) Prod.fst hm p ((initial, pi), false)
      have heq : piKrausRun K p initial (pi, true) = piKrausRun K p initial (pi, false) :=
        htrue.trans hfalse.symm
      refine ⟨heq, ?_⟩
      intro pred
      rw [heq]

theorem pi_kraus_factors_iff_full_selective_trace_invariant {I O : Type}
    (K : PiInstrument I O) :
    PiFactors K ↔ PiFullTraceInvariant K := by
  constructor
  · intro h i pi
    cases h with
    | intro k hk => exact (hk i (pi, true)).trans (hk i (pi, false)).symm
  · intro h
    refine ⟨fun i pi => piSelectiveTrace K i (pi, false), ?_⟩
    intro i x
    cases x with
    | mk pi b =>
        cases b with
        | false => rfl
        | true => exact h i pi

theorem pi_kraus_event_factors_iff_event_invariant {I O : Type}
    (K : PiInstrument I O) :
    PiEventFactors K ↔
      ∀ i pi e, eventWeight e (piSelectiveTrace K i (pi, true)) =
        eventWeight e (piSelectiveTrace K i (pi, false)) := by
  constructor
  · intro h i pi e
    cases h with
    | intro k hk => exact (hk i (pi, true) e).trans (hk i (pi, false) e).symm
  · intro h
    refine ⟨fun i pi => piSelectiveTrace K i (pi, false), ?_⟩
    intro i x e
    cases x with
    | mk pi b =>
        cases b with
        | false => rfl
        | true => exact h i pi e

/-- Concrete two-branch selective Kraus instrument combining `S3` regauge and `mindLocalStep`
    (with hidden-bit flip on branch 0) vs. a bit-leaking locus-write negative control. -/
def piExampleInstrument (g : VertexGauge) (st : Bool) (inp : ReflInput) :
    PiInstrument Unit Bool :=
  fun _ x =>
    [((false, (x.1.regauge g, !x.2)), 1),
     ((true, (x.1.mindLocalStep st inp, x.2)), 3)]

def piLeakLocusInstrument (g : VertexGauge) (inp : ReflInput) :
    PiInstrument Unit Bool :=
  fun _ x =>
    [((false, (x.1.regauge g, x.2)), 1),
     ((true, (x.1.mindLocalStep x.2 inp, x.2)), 3)]

theorem pi_kraus_example_factors_and_leak_controls
    (g : VertexGauge) (st : Bool) (inp : ReflInput) :
    PiFactors (piExampleInstrument g st inp) ∧
    (∀ p : AdaptiveProtocol Unit Bool,
      piKrausRun (piExampleInstrument g st inp) p false (piStarFlat, true) =
        piKrausRun (piExampleInstrument g st inp) p false (piStarFlat, false)) ∧
    mapDist Prod.fst (piSelectiveTrace (piLeakLocusInstrument g inp) () (piStarFlat, true)) =
      mapDist Prod.fst (piSelectiveTrace (piLeakLocusInstrument g inp) () (piStarFlat, false)) ∧
    ¬ PiFullTraceInvariant (piLeakLocusInstrument g inp) ∧
    ¬ PiFactors (piLeakLocusInstrument g inp) := by
  have hfac : PiFactors (piExampleInstrument g st inp) := by
    refine ⟨fun _ pi => [((false, pi.regauge g), 1), ((true, pi.mindLocalStep st inp), 3)], ?_⟩
    intro _ x
    cases x with
    | mk pi b => cases b <;> rfl
  refine ⟨hfac, ?_, rfl, ?_, ?_⟩
  · intro p
    exact (pi_kraus_product_lift_preserves_all_branch_weights
      (piExampleInstrument g st inp) hfac p false piStarFlat).1
  · intro hinv
    have h0 := hinv () piStarFlat
    have hstamp :
        ((piStarFlat.mindLocalStep true inp).locusAStamp) =
          ((piStarFlat.mindLocalStep false inp).locusAStamp) := by
      have htail := congrArg
        (fun xs : Dist (Bool × EnactedCarrierPi) =>
          match xs with
          | _ :: y :: _ => y.1.2.locusAStamp
          | _ => false) h0
      exact htail
    exact Bool.noConfusion hstamp
  · intro hbad
    have hinv := (pi_kraus_factors_iff_full_selective_trace_invariant
      (piLeakLocusInstrument g inp)).mp hbad
    have h0 := hinv () piStarFlat
    have hstamp :
        ((piStarFlat.mindLocalStep true inp).locusAStamp) =
          ((piStarFlat.mindLocalStep false inp).locusAStamp) := by
      have htail := congrArg
        (fun xs : Dist (Bool × EnactedCarrierPi) =>
          match xs with
          | _ :: y :: _ => y.1.2.locusAStamp
          | _ => false) h0
      exact htail
    exact Bool.noConfusion hstamp

end Chalmers.ManyShadowsUnifiedCarrier

#print axioms Chalmers.ManyShadowsUnifiedCarrier.pi_concrete_inhabited_and_well_typed
#print axioms Chalmers.ManyShadowsUnifiedCarrier.four_shadows_share_local_global_obstruction
#print axioms Chalmers.ManyShadowsUnifiedCarrier.obstructions_use_stripped_local_projections
#print axioms Chalmers.ManyShadowsUnifiedCarrier.mind_locus_write_preserves_qm_nosignaling
#print axioms Chalmers.ManyShadowsUnifiedCarrier.local_frame_regauging_preserves_qm_visibility_and_mind_trace
#print axioms Chalmers.ManyShadowsUnifiedCarrier.ghz_and_reflective_separation_coexist_on_pi
#print axioms Chalmers.ManyShadowsUnifiedCarrier.disjoint_causal_swap_commutes_across_all_shadows
#print axioms Chalmers.ManyShadowsUnifiedCarrier.drop_qm_phase_collapses_to_local_ceiling
#print axioms Chalmers.ManyShadowsUnifiedCarrier.drop_sr_causal_collapses_proper_time_asymmetry
#print axioms Chalmers.ManyShadowsUnifiedCarrier.valid_timelike_sr_factors
#print axioms Chalmers.ManyShadowsUnifiedCarrier.bare_shadow_terms_full_trace_zero_leak
#print axioms Chalmers.ManyShadowsUnifiedCarrier.drop_encounter_terms_collapses_qualia_stalk
#print axioms Chalmers.ManyShadowsUnifiedCarrier.n2_five_row_anti_collapse_matrix
#print axioms Chalmers.ManyShadowsUnifiedCarrier.erase_gr_connection_loses_holonomy_and_readout_recovery
#print axioms Chalmers.ManyShadowsUnifiedCarrier.drop_mind_locus_write_collapses_freshness_retention
#print axioms Chalmers.ManyShadowsUnifiedCarrier.n2_no_terms_free_all_shadow_isomorphism
#print axioms Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_product_lift_preserves_all_branch_weights
#print axioms Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_factors_iff_full_selective_trace_invariant
#print axioms Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_event_factors_iff_event_invariant
#print axioms Chalmers.ManyShadowsUnifiedCarrier.pi_kraus_example_factors_and_leak_controls
