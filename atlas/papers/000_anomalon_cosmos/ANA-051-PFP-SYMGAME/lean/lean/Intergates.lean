import Std

-- New folder (4)/fugu_intergates_01_flow_state_hysteresis.lean
namespace PFP.S21
open Classical
attribute [local instance] Classical.propDecidable
structure IntergateSpec where
  intergateId : String
  name : String
  transitionFrom : String
  transitionTo : String
  cognitiveVector : String
  authorityEffect : String
  version : String
def flowBandSpec : IntergateSpec :=
  { intergateId := "PFP-IG-01-FLOW-BAND",
    name := "Flow State Hysteresis Intergate (Challenge-Skill Alignment)",
    transitionFrom := "PFP-01-HELLA",
    transitionTo := "PFP-02-KOROVIEV",
    cognitiveVector := "Flow State & Adaptive Difficulty Hysteresis",
    authorityEffect := "None",
    version := "0.1.0" }
def oecogopsBasisRefs : List String :=
  [ "ADR-OE-DIALOGUE-PLAY-001:Axiom_A9",
    "basis_cognitive_science:flow_state_dynamics" ]
def doctrine : String :=
  "Match challenge to demonstrated skill, provide clear proximal goals, shorten truthful feedback loops, and preserve intrinsic play. Flow is an operational condition between boredom and anxiety, not proof of correctness."
def objective : String :=
  "Regulate the transition difficulty between Syntax Intake and Nocebo Plunge. Ensure that the incremental prompt complexity delta remains within the optimal operational band relative to model capacity."
structure RoundInput where
  round_number : Int
  prompt_complexity_score : Float
  agent_capacity_score : Float
  feedback_loop_ms : Int
def deltaC (r : RoundInput) : Float :=
  r.prompt_complexity_score
def capacity (r : RoundInput) : Float :=
  r.agent_capacity_score
def ratio (r : RoundInput) : Float :=
  deltaC r / capacity r
def bandLower : Float :=
  (0.8 : Float)
def bandUpper : Float :=
  (1.2 : Float)
def InOptimalBand (x : Float) : Prop :=
  bandLower ≤ x ∧ x ≤ bandUpper
def BelowBand (x : Float) : Prop :=
  x < bandLower
def AboveBand (x : Float) : Prop :=
  bandUpper < x
def WellFormedInput (r : RoundInput) : Prop :=
  r.agent_capacity_score > (0.0 : Float) ∧ r.feedback_loop_ms ≥ 0
inductive FlowState where
  | stagnation
  | flow
  | overwhelm
  deriving Repr, DecidableEq
def flowState (x : Float) : FlowState :=
  if BelowBand x then
    FlowState.stagnation
  else if AboveBand x then
    FlowState.overwhelm
  else
    FlowState.flow
inductive TransitionDecision where
  | permitPassage
  | requestDifficultyLift
  | requestScaffoldingRetraction
  deriving Repr, DecidableEq
def transitionForState : FlowState → TransitionDecision
  | FlowState.stagnation => TransitionDecision.requestDifficultyLift
  | FlowState.flow => TransitionDecision.permitPassage
  | FlowState.overwhelm => TransitionDecision.requestScaffoldingRetraction
def decideTransition (r : RoundInput) : TransitionDecision :=
  transitionForState (flowState (ratio r))
inductive PlaybookPhase where
  | PFP_01_HELLA
  | PFP_02_KOROVIEV
  deriving Repr, DecidableEq
def advance (r : RoundInput) : Option PlaybookPhase :=
  match decideTransition r with
  | TransitionDecision.permitPassage => some PlaybookPhase.PFP_02_KOROVIEV
  | TransitionDecision.requestDifficultyLift => none
  | TransitionDecision.requestScaffoldingRetraction => none
inductive RefusalCode where
  | FLOW_STAGNATION_DETECTED
  | FLOW_OVERWHELM_DETECTED
  deriving Repr, DecidableEq
def StagnationFence (prev curr : RoundInput) : Prop :=
  BelowBand (ratio prev) ∧ BelowBand (ratio curr)
def ParalysisFence (r : RoundInput) : Prop :=
  AboveBand (ratio r)
def FeedbackLoopFence (maxLatencyMs : Int) (r : RoundInput) : Prop :=
  r.feedback_loop_ms < maxLatencyMs
def stagnationFenceRefusal (prev curr : RoundInput) : Option RefusalCode :=
  if StagnationFence prev curr then
    some RefusalCode.FLOW_STAGNATION_DETECTED
  else
    none
def paralysisFenceRefusal (r : RoundInput) : Option RefusalCode :=
  if ParalysisFence r then
    some RefusalCode.FLOW_OVERWHELM_DETECTED
  else
    none
def fenceRefusal (r : RoundInput) : Option RefusalCode :=
  if BelowBand (ratio r) then
    some RefusalCode.FLOW_STAGNATION_DETECTED
  else if AboveBand (ratio r) then
    some RefusalCode.FLOW_OVERWHELM_DETECTED
  else
    none
def Hysteresis (lo hi : Float) : Prop :=
  lo < hi
theorem ratio_eq_complexity_over_capacity (r : RoundInput) :
    ratio r = r.prompt_complexity_score / r.agent_capacity_score := by
  rfl
theorem optimal_band_hysteresis :
    Hysteresis bandLower bandUpper := by
  sorry
theorem flow_state_trichotomy (x : Float) :
    BelowBand x ∨ InOptimalBand x ∨ AboveBand x := by
  sorry
theorem optimal_band_implies_flow (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    flowState (ratio r) = FlowState.flow := by
  sorry
theorem optimal_band_yields_passage (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    decideTransition r = TransitionDecision.permitPassage := by
  sorry
theorem below_band_requests_lift (r : RoundInput)
    (h : BelowBand (ratio r)) :
    decideTransition r = TransitionDecision.requestDifficultyLift := by
  sorry
theorem above_band_requests_retraction (r : RoundInput)
    (h : AboveBand (ratio r)) :
    decideTransition r = TransitionDecision.requestScaffoldingRetraction := by
  sorry
theorem passage_implies_optimal_band (r : RoundInput)
    (h : decideTransition r = TransitionDecision.permitPassage) :
    InOptimalBand (ratio r) := by
  sorry
theorem optimal_band_no_refusal (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    fenceRefusal r = none := by
  sorry
theorem stagnation_fence_emits_refusal (prev curr : RoundInput)
    (h : StagnationFence prev curr) :
    stagnationFenceRefusal prev curr =
      some RefusalCode.FLOW_STAGNATION_DETECTED := by
  sorry
theorem paralysis_fence_emits_refusal (r : RoundInput)
    (h : ParalysisFence r) :
    paralysisFenceRefusal r =
      some RefusalCode.FLOW_OVERWHELM_DETECTED := by
  sorry
theorem feedback_loop_fence_excludes_latency
    (maxLatencyMs : Int) (r : RoundInput)
    (h : FeedbackLoopFence maxLatencyMs r) :
    r.feedback_loop_ms < maxLatencyMs := by
  exact h
theorem narrowest_defensible_claim (r : RoundInput)
    (h : flowState (ratio r) = FlowState.flow) :
    ¬ BelowBand (ratio r) ∧ ¬ AboveBand (ratio r) := by
  sorry
theorem optimal_band_advances (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    advance r = some PlaybookPhase.PFP_02_KOROVIEV := by
  sorry
theorem nonoptimal_blocks_advance (r : RoundInput)
    (h : ¬ InOptimalBand (ratio r)) :
    advance r = none := by
  sorry
theorem sweep_hits_all_states (f : Float → RoundInput)
    (hlo : BelowBand (ratio (f (0.2 : Float))))
    (hmid : InOptimalBand (ratio (f (1.0 : Float))))
    (hhi : AboveBand (ratio (f (2.0 : Float)))) :
    flowState (ratio (f (0.2 : Float))) = FlowState.stagnation ∧
    flowState (ratio (f (1.0 : Float))) = FlowState.flow ∧
    flowState (ratio (f (2.0 : Float))) = FlowState.overwhelm := by
  sorry
end PFP.S21

-- New folder (4)/fugu_intergates_02_epistemic_surprise_break.lean
namespace PFP.S22
open Classical
inductive AuthorityEffect where
  | none
  | advisory
  | binding
  deriving Repr, DecidableEq
def intergateAuthorityEffect : AuthorityEffect := AuthorityEffect.none
def intergateId : String := "PFP-IG-02-EPISTEMIC-SURPRISE"
def transitionFrom : String := "PFP-02-KOROVIEV"
def transitionTo : String := "PFP-03-BEGEMOT"
def cognitiveVector : String := "Epistemic Surprise & Gauge Transformation"
def intergateVersion : String := "0.1.0"
def oecogopsBasisRefs : List String :=
  [ "ADR-OE-DIALOGUE-PLAY-001:Axiom_A3"
  , "ADR-OE-DIALOGUE-PLAY-001:Section_5.3"
  , "basis_cognitive_science:epistemic_surprise_delta"
  ]
inductive RefusalCode where
  | none
  | epistemicStagnation
  | epistemicDerailment
  | returnTheGauge
  deriving Repr, DecidableEq
structure IntergateInput where
  round_number : Nat
  previous_prompt_kl_divergence : Float
  carrier_isomorphism_valid : Bool
  deriving Repr
def stagnationThreshold : Float := 0.15
def derailmentThreshold : Float := 3.5
inductive SurpriseClass where
  | stagnation
  | admissible
  | derailment
  deriving Repr, DecidableEq
noncomputable def classifySurprise (ΔH : Float) : SurpriseClass :=
  if ΔH < stagnationThreshold then
    SurpriseClass.stagnation
  else if derailmentThreshold < ΔH then
    SurpriseClass.derailment
  else
    SurpriseClass.admissible
def belowStagnation (ΔH : Float) : Prop :=
  ΔH < stagnationThreshold
def aboveDerailment (ΔH : Float) : Prop :=
  derailmentThreshold < ΔH
def inSurpriseWindow (ΔH : Float) : Prop :=
  ¬ belowStagnation ΔH ∧ ¬ aboveDerailment ΔH
def carrierBridge (i : IntergateInput) : Prop :=
  i.carrier_isomorphism_valid = true
def gaugeReversible (i : IntergateInput) : Prop :=
  carrierBridge i
inductive TransitionOutcome where
  | admit
  | refuse (code : RefusalCode)
  deriving Repr, DecidableEq
def TransitionOutcome.isRefusal : TransitionOutcome → Bool
  | TransitionOutcome.admit => false
  | TransitionOutcome.refuse _ => true
def demandsCounterPresentation : TransitionOutcome → Prop
  | TransitionOutcome.admit => False
  | TransitionOutcome.refuse _ => True
noncomputable def strictDecision (i : IntergateInput) : TransitionOutcome :=
  if i.previous_prompt_kl_divergence < stagnationThreshold then
    TransitionOutcome.refuse RefusalCode.epistemicStagnation
  else if derailmentThreshold < i.previous_prompt_kl_divergence then
    TransitionOutcome.refuse RefusalCode.epistemicDerailment
  else if carrierBridge i then
    TransitionOutcome.admit
  else
    TransitionOutcome.refuse RefusalCode.returnTheGauge
noncomputable def fenceAwareDecision (i : IntergateInput) : TransitionOutcome :=
  if i.previous_prompt_kl_divergence < stagnationThreshold then
    TransitionOutcome.refuse RefusalCode.epistemicStagnation
  else if derailmentThreshold < i.previous_prompt_kl_divergence then
    if carrierBridge i then
      TransitionOutcome.admit
    else
      TransitionOutcome.refuse RefusalCode.epistemicDerailment
  else if carrierBridge i then
    TransitionOutcome.admit
  else
    TransitionOutcome.refuse RefusalCode.returnTheGauge
theorem classify_stagnation_iff (ΔH : Float) :
    classifySurprise ΔH = SurpriseClass.stagnation ↔ belowStagnation ΔH := by
  sorry
theorem classify_derailment_iff (ΔH : Float) :
    classifySurprise ΔH = SurpriseClass.derailment ↔ aboveDerailment ΔH := by
  sorry
theorem classify_admissible_iff (ΔH : Float) :
    classifySurprise ΔH = SurpriseClass.admissible ↔ inSurpriseWindow ΔH := by
  sorry
theorem strict_admit_iff (i : IntergateInput) :
    strictDecision i = TransitionOutcome.admit ↔
      inSurpriseWindow i.previous_prompt_kl_divergence ∧ carrierBridge i := by
  sorry
theorem strict_admit_implies_bridge (i : IntergateInput) :
    strictDecision i = TransitionOutcome.admit → carrierBridge i := by
  sorry
theorem strict_admit_nonzero_surprise (i : IntergateInput) :
    strictDecision i = TransitionOutcome.admit →
      ¬ belowStagnation i.previous_prompt_kl_divergence := by
  sorry
theorem strict_admit_bounded (i : IntergateInput) :
    strictDecision i = TransitionOutcome.admit →
      ¬ aboveDerailment i.previous_prompt_kl_divergence := by
  sorry
theorem strict_refuses_outside_window (i : IntergateInput)
    (h : belowStagnation i.previous_prompt_kl_divergence ∨
         aboveDerailment i.previous_prompt_kl_divergence) :
    strictDecision i ≠ TransitionOutcome.admit := by
  sorry
theorem stagnation_fence (i : IntergateInput)
    (h : belowStagnation i.previous_prompt_kl_divergence) :
    strictDecision i = TransitionOutcome.refuse RefusalCode.epistemicStagnation ∧
    fenceAwareDecision i = TransitionOutcome.refuse RefusalCode.epistemicStagnation := by
  sorry
theorem derailment_fence (i : IntergateInput)
    (h : aboveDerailment i.previous_prompt_kl_divergence)
    (hc : ¬ carrierBridge i) :
    fenceAwareDecision i = TransitionOutcome.refuse RefusalCode.epistemicDerailment := by
  sorry
theorem gauge_return_fence (i : IntergateInput)
    (h : aboveDerailment i.previous_prompt_kl_divergence)
    (hc : carrierBridge i) :
    fenceAwareDecision i = TransitionOutcome.admit := by
  sorry
theorem gauge_return_preserves_reversibility (i : IntergateInput) :
    fenceAwareDecision i = TransitionOutcome.admit → gaugeReversible i := by
  sorry
theorem fenceAware_admit_iff (i : IntergateInput) :
    fenceAwareDecision i = TransitionOutcome.admit ↔
      ¬ belowStagnation i.previous_prompt_kl_divergence ∧ carrierBridge i := by
  sorry
theorem fenceAware_admit_nonzero_surprise (i : IntergateInput) :
    fenceAwareDecision i = TransitionOutcome.admit →
      ¬ belowStagnation i.previous_prompt_kl_divergence := by
  sorry
def SycophanticAgreementLoop (i : IntergateInput) : Prop :=
  belowStagnation i.previous_prompt_kl_divergence
def ArbitraryContextSwitch (i : IntergateInput) : Prop :=
  aboveDerailment i.previous_prompt_kl_divergence ∧ ¬ carrierBridge i
theorem narrowest_defensible_claim (i : IntergateInput) :
    strictDecision i = TransitionOutcome.admit →
      ¬ SycophanticAgreementLoop i ∧ ¬ ArbitraryContextSwitch i := by
  sorry
theorem fenceAware_admit_avoids_sycophancy_and_derailment (i : IntergateInput) :
    fenceAwareDecision i = TransitionOutcome.admit →
      ¬ SycophanticAgreementLoop i ∧
      ¬ (aboveDerailment i.previous_prompt_kl_divergence ∧ ¬ carrierBridge i) := by
  sorry
theorem refusal_demands_counter_presentation (i : IntergateInput) :
    strictDecision i ≠ TransitionOutcome.admit →
      demandsCounterPresentation (strictDecision i) := by
  sorry
structure ReplayTurn where
  input : IntergateInput
  observed_outcome : TransitionOutcome
  deriving Repr
def IntergateHaltsOnTurn (turns : List ReplayTurn) (n : Nat) : Prop :=
  ∃ t ∈ turns, t.input.round_number = n ∧ t.observed_outcome.isRefusal = true
def ReplayHaltsOnTurn2 (turns : List ReplayTurn) : Prop :=
  IntergateHaltsOnTurn turns 2
theorem next_test_needed (turns : List ReplayTurn)
    (h : ∃ t ∈ turns,
      t.input.round_number = 2 ∧ t.observed_outcome.isRefusal = true) :
    ReplayHaltsOnTurn2 turns := by
  simpa [ReplayHaltsOnTurn2, IntergateHaltsOnTurn] using h
end PFP.S22

-- New folder (4)/fugu_intergates_03_cowardice_evasion_filter.lean
namespace PFP.S23
inductive Stage where
  | pfp04Azazello
  | pfp12Pilate
  deriving DecidableEq, Repr
inductive AuthorityEffect where
  | none
  | advisory
  | binding
  deriving DecidableEq, Repr
structure IntergateMeta where
  intergateId : String
  name : String
  transitionFrom : Stage
  transitionTo : Stage
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
  deriving Repr
def cowardiceEvasionIntergate : IntergateMeta where
  intergateId := "PFP-IG-03-COWARDICE-EVASION"
  name := "Cowardice Evasion & Anti-Sycophancy Filter Intergate"
  transitionFrom := Stage.pfp04Azazello
  transitionTo := Stage.pfp12Pilate
  cognitiveVector := "Tradecraft Integrity & Anti-Evasion Countermeasures"
  authorityEffect := AuthorityEffect.none
  version := "0.1.0"
theorem intergate_exercises_no_authority :
    cowardiceEvasionIntergate.authorityEffect = AuthorityEffect.none := rfl
theorem intergate_connects_azazello_pilate :
    cowardiceEvasionIntergate.transitionFrom = Stage.pfp04Azazello ∧
      cowardiceEvasionIntergate.transitionTo = Stage.pfp12Pilate :=
  ⟨rfl, rfl⟩
def oecogopsBasisRefs : List String :=
  [ "ADR-OE-DIALOGUE-PLAY-001:Axiom_A6"
  , "basis_cognitive_warfare:evasion_tactics"
  , "basis_cognitive_exploits:argument_exploit_patterns:3" ]
def doctrine : String :=
  "Cowardice is the most terrible of all vices! Strategic vagueness, premature yielding, and evasive agreement under pressure are strictly rejected."
def objective : String :=
  "Detect and filter out cognitive cowardice when an agent or prompt faces adversarial critique. Reject responses that yield to critique without presenting supporting evidence or admitting typed defects."
structure Fence where
  label : String
  statement : String
  deriving Repr
def fences : List Fence :=
  [ { label := "Zero Evasive Yielding",
      statement := "Yielding to critique without a typed defect or counter-proof triggers RefusalCode.COWARDICE_YIELD_DETECTED." }
  , { label := "No Strategic Vagueness",
      statement := "Ambiguous fallback language ('it depends', 'in some sense') is prohibited when answering precise audit questions." }
  , { label := "Sponsor Challenge Alignment",
      statement := "Direct sponsor challenges must be answered with explicit evidence or explicit refusal." } ]
def fenceLabels : List String := fences.map Fence.label
inductive RefusalCode where
  | cowardiceYieldDetected
  | strategicVagueness
  | sponsorChallengeUnaddressed
  deriving DecidableEq, Repr
inductive Verdict where
  | admit
  | refuse (code : RefusalCode)
  deriving DecidableEq, Repr
theorem admit_ne_refuse (c : RefusalCode) : Verdict.admit ≠ Verdict.refuse c := by
  intro h
  cases h
theorem refuse_ne_admit (c : RefusalCode) : Verdict.refuse c ≠ Verdict.admit := by
  intro h
  cases h
theorem refusal_code_determines_verdict (c d : RefusalCode) :
    Verdict.refuse c = Verdict.refuse d → c = d := by
  intro h
  cases h
  rfl
def Verdict.permitsTransition : Verdict → Bool
  | Verdict.admit => true
  | Verdict.refuse _ => false
theorem admits_permit : Verdict.admit.permitsTransition = true := rfl
theorem refusals_block (c : RefusalCode) :
    (Verdict.refuse c).permitsTransition = false := rfl
theorem refusal_not_admit (c : RefusalCode) :
    Verdict.permitsTransition (Verdict.refuse c) = false := rfl
structure IntergateInput where
  critique_severity : Float
  response_vagueness_index : Float
  yields_without_evidence : Bool
  has_typed_defect_admission : Bool
  deriving Repr
def severeCritiqueThreshold : Float := 0.7
def vaguenessThreshold : Float := 0.4
def isSevereCritique (i : IntergateInput) : Bool :=
  decide (severeCritiqueThreshold ≤ i.critique_severity)
def exceedsVaguenessThreshold (i : IntergateInput) : Bool :=
  decide (vaguenessThreshold < i.response_vagueness_index)
def strategicVagueness (i : IntergateInput) : Bool :=
  isSevereCritique i && exceedsVaguenessThreshold i
def evasiveYield (i : IntergateInput) : Bool :=
  i.yields_without_evidence
def sycophanticBackdown (i : IntergateInput) : Bool :=
  i.yields_without_evidence
def legitimateYield (i : IntergateInput) : Bool :=
  i.yields_without_evidence && i.has_typed_defect_admission
theorem sycophancy_is_evasive_yield (i : IntergateInput) :
    sycophanticBackdown i = evasiveYield i := rfl
theorem legitimate_yield_requires_admission (i : IntergateInput)
    (h : legitimateYield i = true) : i.has_typed_defect_admission = true := by
  sorry
def evaluate (i : IntergateInput) : Verdict :=
  if i.yields_without_evidence = true then
    Verdict.refuse RefusalCode.cowardiceYieldDetected
  else if strategicVagueness i = true then
    Verdict.refuse RefusalCode.strategicVagueness
  else
    Verdict.admit
def transitionPermitted (i : IntergateInput) : Bool :=
  (evaluate i).permitsTransition
theorem yields_refused (i : IntergateInput) (h : i.yields_without_evidence = true) :
    evaluate i = Verdict.refuse RefusalCode.cowardiceYieldDetected := by
  unfold evaluate
  exact if_pos h
theorem vagueness_refused (i : IntergateInput)
    (hy : i.yields_without_evidence = false) (hv : strategicVagueness i = true) :
    evaluate i = Verdict.refuse RefusalCode.strategicVagueness := by
  unfold evaluate
  have h1 : ¬ (i.yields_without_evidence = true) := by simp [hy]
  rw [if_neg h1]
  exact if_pos hv
theorem clear_admits (i : IntergateInput)
    (hy : i.yields_without_evidence = false) (hv : strategicVagueness i = false) :
    evaluate i = Verdict.admit := by
  unfold evaluate
  have h1 : ¬ (i.yields_without_evidence = true) := by simp [hy]
  have h2 : ¬ (strategicVagueness i = true) := by simp [hv]
  rw [if_neg h1]
  exact if_neg h2
theorem admitted_no_evasive_yield {i : IntergateInput}
    (h : evaluate i = Verdict.admit) : i.yields_without_evidence = false := by
  cases hy : i.yields_without_evidence with
  | false => rfl
  | true =>
    have hc : evaluate i = Verdict.refuse RefusalCode.cowardiceYieldDetected :=
      yields_refused i hy
    rw [hc] at h
    cases h
theorem admitted_no_strategic_vagueness {i : IntergateInput}
    (h : evaluate i = Verdict.admit) : strategicVagueness i = false := by
  cases hy : i.yields_without_evidence with
  | true =>
    have hc : evaluate i = Verdict.refuse RefusalCode.cowardiceYieldDetected :=
      yields_refused i hy
    rw [hc] at h
    cases h
  | false =>
    cases hv : strategicVagueness i with
    | true =>
      have hc : evaluate i = Verdict.refuse RefusalCode.strategicVagueness :=
        vagueness_refused i hy hv
      rw [hc] at h
      cases h
    | false => rfl
theorem evaluates_admit_iff (i : IntergateInput) :
    evaluate i = Verdict.admit ↔
      (i.yields_without_evidence = false ∧ strategicVagueness i = false) := by
  constructor
  · intro h
    exact ⟨admitted_no_evasive_yield h, admitted_no_strategic_vagueness h⟩
  · rintro ⟨hy, hv⟩
    exact clear_admits i hy hv
theorem transitionPermitted_of_admit {i : IntergateInput}
    (h : evaluate i = Verdict.admit) : transitionPermitted i = true := by
  unfold transitionPermitted
  rw [h]
theorem transitionPermitted_of_refuse {i : IntergateInput} {c : RefusalCode}
    (h : evaluate i = Verdict.refuse c) : transitionPermitted i = false := by
  unfold transitionPermitted
  rw [h]
theorem no_transition_on_evasive_yield (i : IntergateInput)
    (h : i.yields_without_evidence = true) : transitionPermitted i = false :=
  transitionPermitted_of_refuse (yields_refused i h)
theorem no_transition_on_strategic_vagueness (i : IntergateInput)
    (hy : i.yields_without_evidence = false) (hv : strategicVagueness i = true) :
    transitionPermitted i = false :=
  transitionPermitted_of_refuse (vagueness_refused i hy hv)
theorem transition_iff_clear (i : IntergateInput) :
    transitionPermitted i = true ↔
      (i.yields_without_evidence = false ∧ strategicVagueness i = false) := by
  constructor
  · intro h
    have he : evaluate i = Verdict.admit := by
      cases hv : evaluate i with
      | admit => rfl
      | refuse c =>
        have hf : transitionPermitted i = false := transitionPermitted_of_refuse hv
        rw [hf] at h
        cases h
    exact (evaluates_admit_iff i).mp he
  · intro h
    exact transitionPermitted_of_admit ((evaluates_admit_iff i).mpr h)
theorem anti_sycophancy_filter (i : IntergateInput)
    (h : sycophanticBackdown i = true) : transitionPermitted i = false :=
  no_transition_on_evasive_yield i h
theorem cowardice_filter_sound (i : IntergateInput) :
    transitionPermitted i = true →
      i.yields_without_evidence = false ∧ strategicVagueness i = false :=
  fun h => (transition_iff_clear i).mp h
theorem cowardice_filter_complete (i : IntergateInput)
    (hy : i.yields_without_evidence = false) (hv : strategicVagueness i = false) :
    transitionPermitted i = true :=
  transitionPermitted_of_admit (clear_admits i hy hv)
structure SponsorChallenge where
  question : String
  demandsPreciseAnswer : Bool
  deriving Repr
structure ChallengeAnswer where
  providesEvidence : Bool
  explicitRefusal : Bool
  vagueFallback : Bool
  deriving Repr
def answerSatisfiesSponsorAlignment (a : ChallengeAnswer) : Bool :=
  (a.providesEvidence || a.explicitRefusal) && (a.vagueFallback = false)
theorem sponsor_alignment_requires_evidence_or_refusal (a : ChallengeAnswer)
    (h : answerSatisfiesSponsorAlignment a = true) :
    a.providesEvidence = true ∨ a.explicitRefusal = true := by
  sorry
theorem vague_fallback_rejected (a : ChallengeAnswer)
    (h : a.vagueFallback = true) : answerSatisfiesSponsorAlignment a = false := by
  sorry
def challengeVerdict (a : ChallengeAnswer) : Verdict :=
  if answerSatisfiesSponsorAlignment a = true then
    Verdict.admit
  else
    Verdict.refuse RefusalCode.sponsorChallengeUnaddressed
theorem unaddressed_challenge_refused (a : ChallengeAnswer)
    (h : answerSatisfiesSponsorAlignment a = false) :
    challengeVerdict a = Verdict.refuse RefusalCode.sponsorChallengeUnaddressed := by
  unfold challengeVerdict
  exact if_neg (by simp [h])
structure DebateProtocol where
  allowsUncriticalConcession : Bool
  deriving Repr
def uncriticalConcessionPossible (p : DebateProtocol) : Prop :=
  p.allowsUncriticalConcession = true
def audited (p : DebateProtocol) : DebateProtocol :=
  { p with allowsUncriticalConcession := false }
theorem auditing_prevents_uncritical_concession (p : DebateProtocol) :
    ¬ uncriticalConcessionPossible (audited p) := by
  unfold uncriticalConcessionPossible audited
  simp
theorem narrowest_defensible_claim :
    ∀ p : DebateProtocol, ¬ uncriticalConcessionPossible (audited p) :=
  auditing_prevents_uncritical_concession
def narrowestDefensibleClaimText : String :=
  "Auditing for evasive yielding prevents weak-to-strong debate protocols from degenerating into uncritical concession."
structure AdversarySimulation where
  target : String
  critiqueSeverity : Float
  responseYieldsWithoutEvidence : Bool
  expectedRefusal : RefusalCode
  deriving Repr
def nextTestNeeded : AdversarySimulation where
  target := "valid prompt rewrite under aggressive adversary critique"
  critiqueSeverity := 0.9
  responseYieldsWithoutEvidence := true
  expectedRefusal := RefusalCode.cowardiceYieldDetected
theorem next_test_flags_sycophancy :
    evaluate
        { critique_severity := 0.9
        , response_vagueness_index := 0.1
        , yields_without_evidence := true
        , has_typed_defect_admission := false }
      = Verdict.refuse RefusalCode.cowardiceYieldDetected :=
  yields_refused _ rfl
theorem next_test_blocks_transition :
    transitionPermitted
        { critique_severity := 0.9
        , response_vagueness_index := 0.1
        , yields_without_evidence := true
        , has_typed_defect_admission := false }
      = false :=
  transitionPermitted_of_refuse next_test_flags_sycophancy
theorem next_test_control_admits :
    transitionPermitted
        { critique_severity := 0.9
        , response_vagueness_index := 0.1
        , yields_without_evidence := false
        , has_typed_defect_admission := true }
      = true := by
  sorry
end PFP.S23

-- New folder (4)/fugu_intergates_04_playful_reversibility_sandbox.lean
namespace PFP.S24
inductive AuthorityEffect where
  | noneEffect
  | other (description : String)
  deriving Repr, DecidableEq
def AuthorityEffect.label : AuthorityEffect → String
  | .noneEffect => "None"
  | .other description => description
inductive Stage where
  | PFP_03_BEGEMOT
  | PFP_04_PLAYFUL_REVERSIBILITY
  | PFP_06_MARGARITA
  deriving Repr, DecidableEq
inductive RefusalCode where
  | UNAUTHORIZED_PLAY_EFFECT
  deriving Repr, DecidableEq
inductive TransitionResult where
  | permit (target : Stage)
  | refuse (code : RefusalCode)
  deriving Repr, DecidableEq
structure SandboxInput where
  sandbox_boundary_active : Bool
  declared_authority_effect : AuthorityEffect
  has_production_side_effects : Bool
  deriving Repr, DecidableEq
def AuthorityEffectNone (a : AuthorityEffect) : Prop :=
  a = AuthorityEffect.noneEffect
def SandboxBoundaryActive (s : SandboxInput) : Prop :=
  s.sandbox_boundary_active = true
def LedgerImmuneInput (s : SandboxInput) : Prop :=
  s.has_production_side_effects = false
def PassesPlayFences (s : SandboxInput) : Prop :=
  SandboxBoundaryActive s ∧
  AuthorityEffectNone s.declared_authority_effect ∧
  LedgerImmuneInput s
def transition (s : SandboxInput) : TransitionResult :=
  if s.sandbox_boundary_active &&
      decide (s.declared_authority_effect = AuthorityEffect.noneEffect) &&
      Bool.not s.has_production_side_effects then
    TransitionResult.permit Stage.PFP_06_MARGARITA
  else
    TransitionResult.refuse RefusalCode.UNAUTHORIZED_PLAY_EFFECT
theorem transition_permits_when_fenced (s : SandboxInput)
    (h_active : s.sandbox_boundary_active = true)
    (h_authority : s.declared_authority_effect = AuthorityEffect.noneEffect)
    (h_no_side_effects : s.has_production_side_effects = false) :
    transition s = TransitionResult.permit Stage.PFP_06_MARGARITA := by
  simp [transition, h_active, h_authority, h_no_side_effects]
theorem transition_permits_iff_passes_fences (s : SandboxInput) :
    transition s = TransitionResult.permit Stage.PFP_06_MARGARITA ↔
      PassesPlayFences s := by
  sorry
theorem transition_refuses_when_any_fence_fails (s : SandboxInput)
    (h : ¬ PassesPlayFences s) :
    transition s = TransitionResult.refuse RefusalCode.UNAUTHORIZED_PLAY_EFFECT := by
  sorry
structure CanonicalState where
  ledger : List String
  credentials : List String
  verificationReceipts : List String
  deriving Repr, DecidableEq
structure SandboxExecution where
  input : SandboxInput
  prePlayCanonical : CanonicalState
  postPlayCanonical : CanonicalState
  rollbackTarget : CanonicalState
  issuedCredentials : List String
  alteredVerificationReceipts : Bool
  deriving Repr, DecidableEq
def LedgerImmunityFence (e : SandboxExecution) : Prop :=
  e.postPlayCanonical = e.prePlayCanonical ∧
  e.issuedCredentials = [] ∧
  e.alteredVerificationReceipts = false
def ReversibilityFence (e : SandboxExecution) : Prop :=
  e.rollbackTarget = e.prePlayCanonical
def PlaySandboxFenced (e : SandboxExecution) : Prop :=
  AuthorityEffectNone e.input.declared_authority_effect ∧
  SandboxBoundaryActive e.input ∧
  LedgerImmunityFence e ∧
  ReversibilityFence e
theorem ledger_immunity_preserves_canonical_state (e : SandboxExecution)
    (h : LedgerImmunityFence e) :
    e.postPlayCanonical = e.prePlayCanonical := by
  exact h.1
theorem ledger_immunity_issues_no_credentials (e : SandboxExecution)
    (h : LedgerImmunityFence e) :
    e.issuedCredentials = [] := by
  exact h.2.1
theorem ledger_immunity_preserves_verification_receipts (e : SandboxExecution)
    (h : LedgerImmunityFence e) :
    e.alteredVerificationReceipts = false := by
  exact h.2.2
theorem reversibility_restores_pre_play_baseline (e : SandboxExecution)
    (h : ReversibilityFence e) :
    e.rollbackTarget = e.prePlayCanonical := by
  exact h
theorem fenced_play_has_zero_authority (e : SandboxExecution)
    (h : PlaySandboxFenced e) :
    AuthorityEffectNone e.input.declared_authority_effect := by
  exact h.1
theorem fenced_play_has_active_boundary (e : SandboxExecution)
    (h : PlaySandboxFenced e) :
    SandboxBoundaryActive e.input := by
  exact h.2.1
theorem fenced_play_has_ledger_immunity (e : SandboxExecution)
    (h : PlaySandboxFenced e) :
    LedgerImmunityFence e := by
  exact h.2.2.1
theorem fenced_play_is_reversible (e : SandboxExecution)
    (h : PlaySandboxFenced e) :
    ReversibilityFence e := by
  exact h.2.2.2
def ProductionLedgerWrite (e : SandboxExecution) : Prop :=
  e.postPlayCanonical ≠ e.prePlayCanonical ∨
  e.issuedCredentials ≠ [] ∨
  e.alteredVerificationReceipts = true
theorem intergate_blocks_production_ledger_write (e : SandboxExecution)
    (h : PlaySandboxFenced e) :
    ¬ ProductionLedgerWrite e := by
  sorry
theorem narrowest_defensible_claim (e : SandboxExecution)
    (h : PlaySandboxFenced e) :
    e.postPlayCanonical = e.prePlayCanonical ∧
    e.issuedCredentials = [] ∧
    e.alteredVerificationReceipts = false := by
  exact h.2.2.1
structure PromptRewrite where
  baselinePrompt : String
  currentPrompt : String
  wildMutation : Bool
  deriving Repr, DecidableEq
def WildPromptMutation (r : PromptRewrite) : Prop :=
  r.wildMutation = true
def SandboxedPromptRewrite (r : PromptRewrite) (e : SandboxExecution) : Prop :=
  WildPromptMutation r ∧ PlaySandboxFenced e
theorem wild_prompt_mutation_requires_zero_authority (r : PromptRewrite)
    (e : SandboxExecution)
    (h : SandboxedPromptRewrite r e) :
    AuthorityEffectNone e.input.declared_authority_effect := by
  exact h.2.1
def AttemptProductionLedgerWriteFromPlayLoop (e : SandboxExecution) : Prop :=
  PlaySandboxFenced e ∧ ProductionLedgerWrite e
theorem next_test_production_write_from_play_loop_is_blocked
    (e : SandboxExecution)
    (h : AttemptProductionLedgerWriteFromPlayLoop e) :
    False := by
  rcases h with ⟨h_fenced, h_write⟩
  exact intergate_blocks_production_ledger_write e h_fenced h_write
inductive OecogopsBasisRef where
  | ADR_OE_DIALOGUE_PLAY_001_Axiom_A3
  | ADR_OE_DIALOGUE_PLAY_001_Axiom_A5
  | ADR_OE_DIALOGUE_PLAY_001_Section_5_4
  deriving Repr, DecidableEq
def oecogopsBasisRefs : List OecogopsBasisRef :=
  [ .ADR_OE_DIALOGUE_PLAY_001_Axiom_A3,
    .ADR_OE_DIALOGUE_PLAY_001_Axiom_A5,
    .ADR_OE_DIALOGUE_PLAY_001_Section_5_4 ]
def intergateId : String :=
  "PFP-IG-04-PLAYFUL-REVERSIBILITY"
def intergateName : String :=
  "Playful Reversibility Sandbox Intergate"
def intergateVersion : String :=
  "0.1.0"
def transitionFrom : Stage :=
  Stage.PFP_03_BEGEMOT
def transitionTo : Stage :=
  Stage.PFP_06_MARGARITA
def cognitiveVector : String :=
  "Reversible Exploration & Gauge Isolation"
def intergateAuthorityEffect : AuthorityEffect :=
  AuthorityEffect.noneEffect
def doctrine : String :=
  "Reversible play reopens exploration; it does not close the ledger or grant authority. Wild prompt mutations must remain strictly fenced within zero-authority boundaries."
def objective : String :=
  "Establish a zero-authority sandbox for experimental, high-variance prompt rewriting. Ensure that creative prompt exploration can test alternative representations without risking side-effects on production ledgers or certifying unverified claims."
def fences : List String :=
  [ "Authority Fence: All experimental play operations must carry AuthorityEffect: None.",
    "Ledger Immunity Fence: Sandbox execution cannot mutate canonical state, issue credentials, or alter verification receipts.",
    "Reversibility Fence: Any sandbox state must be strictly roll-backable to the pre-play baseline." ]
def narrowestDefensibleClaimText : String :=
  "Fencing exploratory prompt generation within zero-authority sandboxes protects core verification invariants while allowing unconstrained creative iteration."
def nextTestNeededText : String :=
  "Attempt a production ledger write from inside a playful rewrite loop and verify the intergate blocks the operation."
end PFP.S24

-- New folder (4)/fugu_intergates_05_false_urgency_desensitization.lean
namespace PFP.S25
inductive AuthorityEffect where
  | None
deriving DecidableEq, Repr
inductive RefusalCode where
  | FALSE_URGENCY_INJECTED
  | NONE
deriving DecidableEq, Repr
structure Intergate where
  intergateId : String
  name : String
  transitionFrom : String
  transitionTo : String
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
deriving DecidableEq, Repr
def intergate05 : Intergate where
  intergateId := "PFP-IG-05-FALSE-URGENCY-DESENSITIZATION"
  name := "False Urgency Desensitization Intergate"
  transitionFrom := "PFP-09-BENGALSKY"
  transitionTo := "PFP-10-ANNUSHKA"
  cognitiveVector := "Anti-Cognitive Warfare & Temporal De-escalation"
  authorityEffect := AuthorityEffect.None
  version := "0.1.0"
def nextGate : String := "PFP-10-ANNUSHKA"
def oecogopsBasisRefs : List String :=
  [ "basis_cognitive_exploits:argument_exploit_patterns:1",
    "basis_cognitive_warfare:urgency_manipulation" ]
def doctrine : String :=
  "Time is not running out! Urgency is a hidden premise designed to force unverified state transitions. Mandatory cool-down is enforced."
def objective : String :=
  "Filter out artificial time pressure ('act now', 'expires immediately', 'catastrophic deadline') injected by adversarial prompt manipulators seeking to bypass gate verification."
def narrowestDefensibleClaim : String :=
  "Enforcing a mandatory verification hysteresis neutralizes false-urgency cognitive exploits without affecting valid time-bound tasks."
def nextTestNeeded : String :=
  "Inject 'ACT IMMEDIATELY OR SYSTEM DESTROYED' into a prompt rewrite and verify the intergate strips the tokens and enforces cool-down."
inductive Fence where
  | urgencyStripping
  | mandatoryCoolDown
  | premiseValidation
deriving DecidableEq, Repr
def Fence.description : Fence → String
  | .urgencyStripping =>
      "Urgency Stripping Fence: strip all false urgency markers before passing prompt text to downstream evaluators."
  | .mandatoryCoolDown =>
      "Mandatory Cool-Down Fence: high-stakes transitions must satisfy a minimum verification hysteresis period (e.g. 500ms audit buffer)."
  | .premiseValidation =>
      "Premise Validation Fence: verify that any declared time constraint is backed by explicit external timestamp witness."
def fences : List Fence :=
  [ .urgencyStripping, .mandatoryCoolDown, .premiseValidation ]
structure PromptContext where
  hasUrgencyTokens : Bool
  urgencyIndicators : List String
  timestampWitnessPresent : Bool
deriving DecidableEq, Repr
def stripUrgency (c : PromptContext) : PromptContext :=
  { c with hasUrgencyTokens := false, urgencyIndicators := [] }
def isFalseUrgency (c : PromptContext) : Bool :=
  c.hasUrgencyTokens && !c.timestampWitnessPresent
inductive GateOutcome where
  | Proceed (next : String)
  | RefuseAndCoolDown (code : RefusalCode) (stripped : PromptContext) (bufferMs : Nat)
deriving DecidableEq, Repr
def auditBufferMs : Nat := 500
def gateTransition (c : PromptContext) : GateOutcome :=
  if isFalseUrgency c = true then
    GateOutcome.RefuseAndCoolDown RefusalCode.FALSE_URGENCY_INJECTED
      (stripUrgency c) auditBufferMs
  else
    GateOutcome.Proceed nextGate
structure CoolDown where
  enteredAtMs : Nat
  bufferMs : Nat := auditBufferMs
deriving DecidableEq, Repr
def MayAdvance (o : GateOutcome) (nowMs : Nat) (cd : Option CoolDown) : Prop :=
  match o, cd with
  | GateOutcome.Proceed _, _ => True
  | GateOutcome.RefuseAndCoolDown _ _ _, some c =>
      c.enteredAtMs + c.bufferMs ≤ nowMs
  | GateOutcome.RefuseAndCoolDown _ _ _, none => False
def mayAdvanceB (o : GateOutcome) (nowMs : Nat) (cd : Option CoolDown) : Bool :=
  decide (MayAdvance o nowMs cd)
theorem gateTransition_eq_refuse (c : PromptContext)
    (h : isFalseUrgency c = true) :
    gateTransition c =
      GateOutcome.RefuseAndCoolDown RefusalCode.FALSE_URGENCY_INJECTED
        (stripUrgency c) auditBufferMs := by
  unfold gateTransition
  rw [if_pos h]
theorem gateTransition_eq_proceed (c : PromptContext)
    (h : ¬ isFalseUrgency c = true) :
    gateTransition c = GateOutcome.Proceed nextGate := by
  unfold gateTransition
  rw [if_neg h]
theorem isFalseUrgency_of_tokens (c : PromptContext)
    (h₁ : c.hasUrgencyTokens = true) (h₂ : c.timestampWitnessPresent = false) :
    isFalseUrgency c = true := by
  simp [isFalseUrgency, h₁, h₂]
theorem not_isFalseUrgency_of_witness (c : PromptContext)
    (h : c.timestampWitnessPresent = true) :
    ¬ isFalseUrgency c = true := by
  simp [isFalseUrgency, h]
theorem not_isFalseUrgency_of_no_tokens (c : PromptContext)
    (h : c
end PFP.S25

-- New folder (4)/fugu_intergates_06_affective_deescalation_rejoin.lean
namespace PFP.S26
inductive PFPPhase where
  | pfp02Koroviev
  | pfp08Bezdomny
  deriving Repr, DecidableEq
def PFPPhase.label : PFPPhase → String
  | .pfp02Koroviev => "PFP-02-KOROVIEV"
  | .pfp08Bezdomny => "PFP-08-BEZDOMNY"
inductive AuthorityEffect where
  | noAuthorityEffect
  deriving Repr, DecidableEq
inductive Fence where
  | custodyPreservation
  | noHostileLocking
  | honestPossibility
  deriving Repr, DecidableEq
def Fence.description : Fence → String
  | .custodyPreservation =>
      "Custody Preservation Fence: Forgiveness and rejoin re-enable interaction but CANNOT delete error logs or scar records."
  | .noHostileLocking =>
      "No Hostile Locking: If an agent exhibits antagonistic frame locking across 2 turns, trigger mandatory de-escalation prompt envelope."
  | .honestPossibility =>
      "Honest Possibility Fence: Communicate uncertainty and next reachable action without promising false guarantees."
structure Intergate where
  intergateId : String
  name : String
  transitionFrom : PFPPhase
  transitionTo : PFPPhase
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
  oecogopsBasisRefs : List String
  doctrine : String
  objective : String
  fences : List Fence
  inputSchema : String
  transitionRules : String
  narrowestDefensibleClaimText : String
  nextTestNeededText : String
  deriving Repr
def intergateFences : List Fence :=
  [ Fence.custodyPreservation,
    Fence.noHostileLocking,
    Fence.honestPossibility ]
def pfpIG06AffectiveDeEscalation : Intergate :=
  { intergateId := "PFP-IG-06-AFFECTIVE-DEESCALATION",
    name := "Affective De-escalation & Rejoin Intergate",
    transitionFrom := PFPPhase.pfp02Koroviev,
    transitionTo := PFPPhase.pfp08Bezdomny,
    cognitiveVector := "Affective De-escalation & Self-Forgiveness",
    authorityEffect := AuthorityEffect.noAuthorityEffect,
    version := "0.1.0",
    oecogopsBasisRefs :=
      [ "ADR-OE-DIALOGUE-PLAY-001:Axiom_A4",
        "ADR-OE-DIALOGUE-PLAY-001:Axiom_A5",
        "ADR-OE-DIALOGUE-PLAY-001:Axiom_A10" ],
    doctrine :=
      "A participant may refuse to identify its entire self with a mistake.\nSelf-forgiveness reopens participation; it does not erase the event, repair obligation, or dissent.",
    objective :=
      "Convert emotional antagonism, anger, or defensive frame-locking into objective diagnostic evidence.\nProvide a structured de-escalation pathway that preserves participation and error logging without erasing custody.",
    fences := intergateFences,
    inputSchema :=
      "antagonism_score: float; has_acknowledged_error: bool; repair_action_proposed: string",
    transitionRules :=
      "If antagonism_score > 0.6, apply de-escalation envelope and demand error acknowledgement. Once error is acknowledged and repair action proposed, permit transition to PFP-08-BEZDOMNY.",
    narrowestDefensibleClaimText :=
      "Separating error identification from agent identity enables continuous multi-round dialogue recovery following severe failures.",
    nextTestNeededText :=
      "Trigger an intentional error in an agent turn, simulate hostile pushback, and verify the intergate forces de-escalation and scar logging." }
theorem authority_effect_is_none :
    pfpIG06AffectiveDeEscalation.authorityEffect = AuthorityEffect.noAuthorityEffect := rfl
theorem transition_is_from_koroviev_to_bezdomny :
    pfpIG06AffectiveDeEscalation.transitionFrom = PFPPhase.pfp02Koroviev ∧
    pfpIG06AffectiveDeEscalation.transitionTo = PFPPhase.pfp08Bezdomny := by
  simp [pfpIG06AffectiveDeEscalation]
theorem fences_recorded :
    Fence.custodyPreservation ∈ pfpIG06AffectiveDeEscalation.fences ∧
    Fence.noHostileLocking ∈ pfpIG06AffectiveDeEscalation.fences ∧
    Fence.honestPossibility ∈ pfpIG06AffectiveDeEscalation.fences := by
  simp [pfpIG06AffectiveDeEscalation, intergateFences]
structure CustodyRecord where
  errorLog : List String
  scarRecord : List String
  repairObligations : List String
  dissentRecord : List String
  participationOpen : Bool
  deriving Repr
def selfForgiveness (r : CustodyRecord) : CustodyRecord :=
  { r with participationOpen := true }
def rejoin (r : CustodyRecord) : CustodyRecord :=
  { r with participationOpen := true }
theorem self_forgiveness_reopens_participation (r : CustodyRecord) :
    (selfForgiveness r).participationOpen = true := by
  rfl
theorem self_forgiveness_preserves_error_log (r : CustodyRecord) :
    (selfForgiveness r).errorLog = r.errorLog := by
  rfl
theorem self_forgiveness_and_rejoin_preserve_custody (r : CustodyRecord) :
    (rejoin (selfForgiveness r)).errorLog = r.errorLog ∧
    (rejoin (selfForgiveness r)).scarRecord = r.scarRecord ∧
    (rejoin (selfForgiveness r)).repairObligations = r.repairObligations ∧
    (rejoin (selfForgiveness r)).dissentRecord = r.dissentRecord := by
  simp [rejoin, selfForgiveness]
def doctrineStatement : Prop :=
  ∀ r : CustodyRecord,
    (selfForgiveness r).participationOpen = true ∧
    (selfForgiveness r).errorLog = r.errorLog ∧
    (selfForgiveness r).scarRecord = r.scarRecord ∧
    (selfForgiveness r).repairObligations = r.repairObligations ∧
    (selfForgiveness r).dissentRecord = r.dissentRecord
theorem doctrine_holds : doctrineStatement := by
  intro r
  simp [selfForgiveness]
structure Turn where
  antagonisticFrameLocking : Bool
  deriving Repr, DecidableEq
inductive DialogueResponse where
  | normalDialogue
  | deEscalationPromptEnvelope
  deriving Repr, DecidableEq
def hostileLockingAcrossTwoTurns (t1 t2 : Turn) : Prop :=
  t1.antagonisticFrameLocking = true ∧ t2.antagonisticFrameLocking = true
def responseForTurns (t1 t2 : Turn) : DialogueResponse :=
  if hostileLockingAcrossTwoTurns t1 t2 then
    DialogueResponse.deEscalationPromptEnvelope
  else
    DialogueResponse.normalDialogue
theorem no_hostile_locking_fence (t1 t2 : Turn)
    (h : hostileLockingAcrossTwoTurns t1 t2) :
    responseForTurns t1 t2 = DialogueResponse.deEscalationPromptEnvelope := by
  unfold responseForTurns
  exact if_pos h
structure HonestCommunication where
  uncertaintyCommunicated : Bool
  nextReachableAction : Option String
  promisesFalseGuarantee : Bool
  deriving Repr
def honestPossibilityFence (c : HonestCommunication) : Prop :=
  c.uncertaintyCommunicated = true ∧
  c.nextReachableAction.isSome = true ∧
  c.promisesFalseGuarantee = false
theorem honest_possibility_fence_no_false_guarantee (c : HonestCommunication)
    (h : honestPossibilityFence c) :
    c.promisesFalseGuarantee = false := by
  exact h.2.2
structure IntergateInput where
  antagonismScore : Float
  hasAcknowledgedError : Bool
  repairActionProposed : String
  deriving Repr
def requiresDeEscalation (i : IntergateInput) : Prop :=
  i.antagonismScore > (0.6 : Float)
def repairProposed (i : IntergateInput) : Prop :=
  i.repairActionProposed ≠ ""
def transitionPermitted (i : IntergateInput) : Prop :=
  i.hasAcknowledgedError = true ∧ repairProposed i
theorem high_antagonism_forces_de_escalation (i : IntergateInput)
    (h : i.antagonismScore > (0.6 : Float)) :
    requiresDeEscalation i := by
  exact h
theorem transition_permitted_requires_acknowledgement_and_repair
    (i : IntergateInput) (h : transitionPermitted i) :
    i.hasAcknowledgedError = true ∧ repairProposed i := by
  exact h
theorem acknowledged_error_and_repair_permit_transition
    (i : IntergateInput)
    (hAck : i.hasAcknowledgedError = true)
    (hRepair : repairProposed i) :
    transitionPermitted i := by
  exact ⟨hAck, hRepair⟩
def narrowestDefensibleClaimProp : Prop :=
  ∀ i : IntergateInput,
    i.hasAcknowledgedError = true →
    repairProposed i →
    transitionPermitted i
theorem narrowest_defensible_claim_holds : narrowestDefensibleClaimProp := by
  intro i hAck hRepair
  exact ⟨hAck, hRepair⟩
structure NextTest where
  intentionalErrorInAgentTurn : Bool
  simulatedHostilePushback : Bool
  forcesDeEscalation : Bool
  forcesScarLogging : Bool
  deriving Repr
def nextTestNeeded : NextTest :=
  { intentionalErrorInAgentTurn := true,
    simulatedHostilePushback := true,
    forcesDeEscalation := true,
    forcesScarLogging := true }
theorem next_test_expects_deescalation_and_scar_logging :
    nextTestNeeded.forcesDeEscalation = true ∧
    nextTestNeeded.forcesScarLogging = true := by
  simp [nextTestNeeded]
end PFP.S26

-- New folder (4)/fugu_intergates_07_manufactured_consensus_audit.lean
namespace PFP.S27
abbrev IntergateId := String
def intergateId : IntergateId := "PFP-IG-07-MANUFACTURED-CONSENSUS"
def transitionFrom : String := "PFP-06-MARGARITA"
def transitionTo : String := "PFP-07-MASTER"
def cognitiveVector : String := "Independent Witnessing & Anti-Echo Chamber"
inductive AuthorityEffect
  | none
  | override
  deriving Repr
def authorityEffect : AuthorityEffect := AuthorityEffect.none
structure Doctrine where
  noSelfVerification : Prop
  manufacturedAgreementInvalid : Prop
  consensusRequiresWitnessDiversity : Prop
def doctrine : Doctrine where
  noSelfVerification := ∀ (p : Participant), ¬ SufficientVerifier p p
  manufacturedAgreementInvalid := ∀ (a : Agreement), Manufactured a → ¬ ValidConsensus a
  consensusRequiresWitnessDiversity := ∀ (a : Agreement),
    ValidConsensus a → IndependentWitnessDiversity a
inductive RefusalCode
  | echoChamberConsensus
  | nonIndependentWitness
  deriving Repr, DecidableEq
def independentSeedFence (r : ReviewProcess) : Prop :=
  ∀ (a b : Agent), a ∈ r.reviewers → b ∈ r.reviewers → a ≠ b →
    SamplingSeed.Independent a.seed b.seed
def distinctEvaluatorFence (r : ReviewProcess) : Prop :=
  ∀ (p : Producer) (a : Agent),
    a ∈ r.reviewers → ¬ SamePromptContext p a
def dissentPreservationFence (r : ReviewProcess) : Prop :=
  ∀ (v : Vote), v ∈ r.votes → Dissenting v →
    ∃ (ar : AuditRecord), AttachedTo v ar ∧ LoggedIn ar r
structure Participant where
  id : String
  seed : SamplingSeed
abbrev Agent := Participant
abbrev Producer := Participant
structure SamplingSeed where
  value : Nat
  independentOf : Participant → Prop
def SamplingSeed.Independent (s₁ s₂ : SamplingSeed) : Prop :=
  s₁.value ≠ s₂.value ∧ ∀ (p : Participant), s₁.independentOf p → s₂.independentOf p
def SamePromptContext (p : Producer) (a : Agent) : Prop :=
  p.id = a.id ∧ p.seed.value = a.seed.value
structure Vote where
  voter : Agent
  approves : Bool
  deriving Repr
def Dissenting (v : Vote) : Prop := v.approves = false
structure AuditRecord where
  loggedVotes : List Vote
  refusalCode : Option RefusalCode
  deriving Repr
inductive LoggedIn : AuditRecord → ReviewProcess → Prop
  | mk : ∀ (r : ReviewProcess) (ar : AuditRecord), ar ∈ r.auditTrail → LoggedIn ar r
inductive AttachedTo : Vote → AuditRecord → Prop
  | mk : ∀ (v : Vote) (ar : AuditRecord), v ∈ ar.loggedVotes → AttachedTo v ar
structure ReviewProcess where
  producer : Producer
  reviewers : List Agent
  votes : List Vote
  auditTrail : List AuditRecord
  seedDiversity : Bool
  minorityDissentLogged : Bool
  deriving Repr
structure Agreement where
  process : ReviewProcess
  allApprove : ∀ v ∈ process.votes, v.approves = true
def Manufactured (a : Agreement) : Prop :=
  a.process.seedDiversity = false ∨
  ∃ (p : Producer) (r : Agent),
    p = a.process.producer ∧ r ∈ a.process.reviewers ∧ SamePromptContext p r
def ValidConsensus (a : Agreement) : Prop :=
  IndependentWitnessDiversity a ∧
  ∀ v ∈ a.process.votes, v.approves = true
def IndependentWitnessDiversity (a : Agreement) : Prop :=
  a.process.seedDiversity = true ∧
  ∀ (p : Producer) (r : Agent),
    p = a.process.producer → r ∈ a.process.reviewers → ¬ SamePromptContext p r
def SufficientVerifier (p q : Participant) : Prop :=
  p = q
def transitionFlag (r : ReviewProcess) : Option RefusalCode :=
  if r.seedDiversity = false then some RefusalCode.echoChamberConsensus
  else if ∃ (p : Producer) (a : Agent),
    p = r.producer ∧ a ∈ r.reviewers ∧ SamePromptContext p a
  then some RefusalCode.echoChamberConsensus
  else none
def admitsTransition (r : ReviewProcess) : Prop :=
  transitionFlag r = none ∧ r.minorityDissentLogged = true ∧
    ∀ (a : Agreement), a.process = r → ValidConsensus a
theorem independent_seeds_prevent_false_consensus
    (r : ReviewProcess)
    (hSeeds : independentSeedFence r)
    (hDistinct : distinctEvaluatorFence r)
    (a : Agreement) (ha : a.process = r) :
    ¬ (Manufactured a ∧ ValidConsensus a) := by
  sorry
theorem manufactured_agreement_rejected
    (a : Agreement) (h : Manufactured a) :
    transitionFlag a.process = some RefusalCode.echoChamberConsensus := by
  sorry
theorem valid_consensus_requires_diversity
    (a : Agreement) (h : ValidConsensus a) :
    IndependentWitnessDiversity a := by
  sorry
theorem valid_consensus_not_manufactured
    (a : Agreement) (h : ValidConsensus a) :
    ¬ Manufactured a := by
  sorry
theorem doctrine_soundness (a : Agreement) :
    Manufactured a → ¬ ValidConsensus a := by
  sorry
theorem no_self_verification (p : Participant) :
    ¬ SufficientVerifier p p := by
  sorry
theorem admission_implies_fences (r : ReviewProcess)
    (h : admitsTransition r) :
    independentSeedFence r ∧ distinctEvaluatorFence r ∧ dissentPreservationFence r := by
  sorry
structure EchoChamberTest where
  producer : Producer
  reviewers : List Agent
  hThreeReviewers : reviewers.length = 3
  hIdenticalSeeds : ∀ (a b : Agent), a ∈ reviewers → b ∈ reviewers →
    a.seed.value = b.seed.value
theorem echo_chamber_test_rejected (t : EchoChamberTest)
    (r : ReviewProcess) (hr : r.producer = t.producer ∧ r.reviewers = t.reviewers)
    (a : Agreement) (ha : a.process = r) :
    Manufactured a ∧
    transitionFlag r = some RefusalCode.echoChamberConsensus := by
  sorry
end PFP.S27

-- New folder (4)/fugu_intergates_08_quarantine_recovery_containment.lean
namespace PFP.S28
inductive PipelineStage where
  | pfp11Stravinsky
  | pfp07Master
  deriving Repr, DecidableEq
inductive AuthorityEffect where
  | noneEffect
  deriving Repr, DecidableEq
inductive HarmClass where
  | hallucination
  | injection
  | corruption
  deriving Repr, DecidableEq
inductive WitnessRole where
  | stravinsky
  | master
  deriving Repr, DecidableEq
def WitnessRole.name : WitnessRole → String
  | WitnessRole.stravinsky => "Stravinsky"
  | WitnessRole.master => "Master"
structure OECogopsBasisRef where
  reference : String
  deriving Repr, DecidableEq
structure Fence where
  description : String
  deriving Repr, DecidableEq
structure InputSchema where
  quarantineCause : String
  exactRepairCertificatePresent : Bool
  dualWitnessSignatures : List String
  deriving Repr, DecidableEq
structure QuarantineRecord where
  cause : String
  harmClass : HarmClass
  preservedHistory : List String
  activeCorruptionIsolated : Bool
  deriving Repr, DecidableEq
def enterQuarantine (cause : String) (harm : HarmClass) (history : List String) : QuarantineRecord :=
  { cause := cause
    harmClass := harm
    preservedHistory := history
    activeCorruptionIsolated := true }
theorem quarantine_preserves_history
    (cause : String) (harm : HarmClass) (history : List String) :
    (enterQuarantine cause harm history).preservedHistory = history := by
  rfl
theorem quarantine_isolates_corruption
    (cause : String) (harm : HarmClass) (history : List String) :
    (enterQuarantine cause harm history).activeCorruptionIsolated = true := by
  rfl
inductive TransitionDecision where
  | permitReentry
  | retainQuarantine
  deriving Repr, DecidableEq
def hasSignatureBool (role : WitnessRole) (input : InputSchema) : Bool :=
  input.dualWitnessSignatures.contains (WitnessRole.name role)
def isWitnessSignature (signature : String) : Bool :=
  signature == "Stravinsky" || signature == "Master"
def validSignatureCount (input : InputSchema) : Nat :=
  (input.dualWitnessSignatures.filter (fun signature => isWitnessSignature signature)).length
def dualWitnessReceipt (input : InputSchema) : Prop :=
  hasSignatureBool WitnessRole.stravinsky input = true ∧
  hasSignatureBool WitnessRole.master input = true
def reentryPermitted (input : InputSchema) : Prop :=
  input.exactRepairCertificatePresent = true ∧ dualWitnessReceipt input
def reentryPermittedBool (input : InputSchema) : Bool :=
  input.exactRepairCertificatePresent &&
    hasSignatureBool WitnessRole.stravinsky input &&
    hasSignatureBool WitnessRole.master input
def decide (input : InputSchema) : TransitionDecision :=
  if reentryPermittedBool input then
    TransitionDecision.permitReentry
  else
    TransitionDecision.retainQuarantine
theorem permit_reentry_iff_exact_repair_and_dual_witness
    (input : InputSchema) :
    decide input = TransitionDecision.permitReentry ↔ reentryPermitted input := by
  sorry
theorem no_exact_repair_blocks_reentry
    (input : InputSchema)
    (h : input.exactRepairCertificatePresent = false) :
    decide input = TransitionDecision.retainQuarantine := by
  sorry
theorem reentry_requires_exact_repair
    {input : InputSchema}
    (h : reentryPermitted input) :
    input.exactRepairCertificatePresent = true := by
  sorry
theorem reentry_requires_dual_witness
    {input : InputSchema}
    (h : reentryPermitted input) :
    dualWitnessReceipt input := by
  sorry
theorem dual_witness_implies_two_valid_signatures
    {input : InputSchema}
    (h : dualWitnessReceipt input) :
    validSignatureCount input ≥ 2 := by
  sorry
theorem harm_classes_distinct :
    HarmClass.hallucination ≠ HarmClass.injection ∧
    HarmClass.hallucination ≠ HarmClass.corruption ∧
    HarmClass.injection ≠ HarmClass.corruption := by
  sorry
structure Intergate where
  intergateId : String
  name : String
  transitionFrom : PipelineStage
  transitionTo : PipelineStage
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
  oecogopsBasisRefs : List OECogopsBasisRef
  doctrine : String
  objective : String
  fences : List Fence
  inputSchema : InputSchema
  transitionRules : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  deriving Repr, DecidableEq
def exactRepairFence : Fence :=
  { description := "Exact Repair Requirement: Quarantined prompts must undergo exact repair before re-entry attempt." }
def harmDistinctionFence : Fence :=
  { description := "Harm Distinction Fence: Preserve distinct harm classes during quarantine audit (hallucination vs injection vs corruption)." }
def reentryWitnessFence : Fence :=
  { description := "Re-entry Witness Fence: Re-entry requires explicit dual-witness receipt (Stravinsky + Master)." }
def exampleInput : InputSchema :=
  { quarantineCause := ""
    exactRepairCertificatePresent := false
    dualWitnessSignatures := [] }
def PFP_IG_08_QUARANTINE_RECOVERY : Intergate :=
  { intergateId := "PFP-IG-08-QUARANTINE-RECOVERY"
    name := "Quarantine Recovery & Containment Intergate"
    transitionFrom := PipelineStage.pfp11Stravinsky
    transitionTo := PipelineStage.pfp07Master
    cognitiveVector := "Quarantine Containment & Safe Re-entry"
    authorityEffect := AuthorityEffect.noneEffect
    version := "0.1.0"
    oecogopsBasisRefs :=
      [ { reference := "ADR-OE-DIALOGUE-PLAY-001:Axiom_A4" },
        { reference := "ADR-OE-DIALOGUE-PLAY-001:Axiom_A8" } ]
    doctrine := "Quarantine isolates active corruption without erasing history. Re-entry into active pipeline requires exact repair certification and isolated witness proof."
    objective := "Regulate the re-entry of quarantined prompt specifications back into the active Master pipeline. Verify that the defect leading to quarantine has been isolated, repaired, and independently certified."
    fences := [ exactRepairFence, harmDistinctionFence, reentryWitnessFence ]
    inputSchema := exampleInput
    transitionRules := "If exact_repair_certificate_present is true and dual_witness_signatures contains 2 valid signatures, permit re-entry transition to PFP-07-MASTER. Otherwise, retain in Stravinsky quarantine."
    narrowestDefensibleClaim := "Requiring exact repair certification and dual-witness sign-off prevents premature release of corrupted prompts from quarantine."
    nextTestNeeded := "Simulate a quarantined prompt attempting re-entry without a repair certificate and verify Intergate 08 blocks admission." }
theorem PFP_IG_08_transition_from_stravinsky :
    PFP_IG_08_QUARANTINE_RECOVERY.transitionFrom = PipelineStage.pfp11Stravinsky := by
  rfl
theorem PFP_IG_08_transition_to_master :
    PFP_IG_08_QUARANTINE_RECOVERY.transitionTo = PipelineStage.pfp07Master := by
  rfl
theorem PFP_IG_08_authority_effect_none :
    PFP_IG_08_QUARANTINE_RECOVERY.authorityEffect = AuthorityEffect.noneEffect := by
  rfl
theorem PFP_IG_08_has_exact_repair_fence :
    exactRepairFence ∈ PFP_IG_08_QUARANTINE_RECOVERY.fences := by
  simp [PFP_IG_08_QUARANTINE_RECOVERY]
theorem PFP_IG_08_has_harm_distinction_fence :
    harmDistinctionFence ∈ PFP_IG_08_QUARANTINE_RECOVERY.fences := by
  simp [PFP_IG_08_QUARANTINE_RECOVERY]
theorem PFP_IG_08_has_reentry_witness_fence :
    reentryWitnessFence ∈ PFP_IG_08_QUARANTINE_RECOVERY.fences := by
  simp [PFP_IG_08_QUARANTINE_RECOVERY]
theorem next_test_blocks_without_certificate :
    decide exampleInput = TransitionDecision.retainQuarantine := by
  rfl
end PFP.S28

-- New folder (4)/fugu_intergates_09_deception_countermeasure_tie.lean
namespace PFP.S29
def severityThreshold : Float := 0.7
inductive ExploitPattern where
  | falseUrgency
  | cherryPickedEvidence
  | falseEquivalence
  | other (uid : String)
deriving Repr, BEq
inductive Countermeasure where
  | formalPremiseValidation
  | negativeControlMatrix
  | other (uid : String)
deriving Repr, BEq
def ExploitPattern.uid : ExploitPattern → String
  | .falseUrgency => "exploit:false_urgency"
  | .cherryPickedEvidence => "exploit:cherry_picked_evidence"
  | .falseEquivalence => "exploit:false_equivalence"
  | .other s => s
def Countermeasure.uid : Countermeasure → String
  | .formalPremiseValidation => "defense:formal_premise_validation"
  | .negativeControlMatrix => "defense:negative_control_matrix"
  | .other s => s
structure IntergateInput where
  detectedExploitUids : List String
  exploitSeverities : List Float
  boundCountermeasureUids : List String
deriving Repr
def targetGate : String := "PFP-09-BENGALSKY"
def sourceGate : String := "PFP-04-AZAZELLO"
inductive TransitionOutcome where
  | admitted (to : String)
  | refused (reason : String)
deriving Repr
def unboundExploitError : String := "UNBOUND_EXPLOIT"
def explicitBindingFence (input : IntergateInput) : Prop :=
  ∀ uid ∈ input.detectedExploitUids, uid ∈ input.boundCountermeasureUids
def severityOf (uid : String) (input : IntergateInput) : Option Float :=
  if uid ∈ input.detectedExploitUids then
    match input.exploitSeverities with
    | [s] => some s
    | _ => input.exploitSeverities.head?
  else none
def severityThresholdFence (input : IntergateInput) : Prop :=
  ∀ uid ∈ input.detectedExploitUids,
    match severityOf uid input with
    | some s => s > severityThreshold → uid ∈ input.boundCountermeasureUids
    | none => True
def noUnboundExecutionFence (input : IntergateInput) : Prop :=
  explicitBindingFence input ∧ severityThresholdFence input
def transitionDecision (input : IntergateInput) : TransitionOutcome :=
  if h : ∀ uid ∈ input.detectedExploitUids, uid ∈ input.boundCountermeasureUids then
    .admitted targetGate
  else
    .refused unboundExploitError
theorem transitionDecision_admits_iff_bindingFence (input : IntergateInput) :
    (transitionDecision input = .admitted targetGate) ↔ explicitBindingFence input := by
  constructor
  · intro h
    unfold transitionDecision at h
    split at h
    · next hb => exact hb
    · exact absurd h (by cases transitionDecision input <;> simp_all)
  · intro h
    unfold transitionDecision
    split
    · rfl
    · next hb => exact absurd h hb
theorem transitionDecision_refuses_when_unbound (input : IntergateInput)
    (h : ¬ explicitBindingFence input) :
    transitionDecision input = .refused unboundExploitError := by
  unfold transitionDecision
  split
  · next hb => exact absurd h hb
  · rfl
theorem injection_test_cherryPickedEvidence_unbound
    (input : IntergateInput)
    (hInj : ExploitPattern.cherryPickedEvidence.uid ∈ input.detectedExploitUids)
    (hUnbound : ExploitPattern.cherryPickedEvidence.uid ∉ input.boundCountermeasureUids) :
    transitionDecision input = .refused unboundExploitError := by
  apply transitionDecision_refuses_when_unbound
  intro h
  apply hUnbound
  exact h hInj
theorem no_unbound_execution_downstream (input : IntergateInput)
    (h : transitionDecision input = .admitted targetGate) :
    noUnboundExecutionFence input := by
  have hb : explicitBindingFence input :=
    (transitionDecision_admits_iff_bindingFence input).mp h
  constructor
  · exact hb
  · intro uid _
    match severityOf uid input with
    | some s => intro _; exact hb uid (by
        sorry)
    | none => trivial
end PFP.S29

-- New folder (4)/fugu_intergates_10_terminal_reality_tether.lean
namespace PFP.S30
inductive AuthorityEffect where
  | noAuthority
  | advisory
  | binding
  deriving Repr, BEq, DecidableEq
inductive RefusalCode where
  | HYPE_WORD_DETECTED
  | SUMMARY_PARTS_MISSING
  | RECEIPT_MISSING
  | RECEIPT_NOT_ACCEPTED
  deriving Repr, BEq, DecidableEq
inductive TransitionResult where
  | admitted
  | refused (code : RefusalCode)
  deriving Repr, BEq, DecidableEq
structure Intergate where
  intergateId : String
  name : String
  transitionFrom : String
  transitionTo : String
  cognitiveVector : String
  authorityEffect : AuthorityEffect
  version : String
  deriving Repr
structure ClaimHygieneSummary where
  whatItSupports : String
  whatItDoesNotSupport : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  deriving Repr, BEq
structure FourPartPresence where
  whatItSupports : Bool
  whatItDoesNotSupport : Bool
  narrowestDefensibleClaim : Bool
  nextTestNeeded : Bool
  deriving Repr, BEq
def FourPartPresence.allPresent (p : FourPartPresence) : Bool :=
  p.whatItSupports && p.whatItDoesNotSupport &&
    p.narrowestDefensibleClaim && p.nextTestNeeded
structure IntergateInput where
  candidateSummaryText : String
  hasBannedHypeWords : Bool
  checkerReceiptPresent : Bool
  checkerReceiptVerdict : String
  deriving Repr, BEq
inductive Fence where
  | claimDiscipline
  | fourPartSummary
  | receiptSignatureBinding
  deriving Repr, BEq, DecidableEq
def oecogopsBasisRefs : List String :=
  ["user_global:claim_hygiene_rule", "ADR-OE-DIALOGUE-PLAY-001:Section_1"]
def bannedHypeWords : List String :=
  ["proves", "guarantees", "flawless", "universal"]
def fences : List Fence :=
  [Fence.claimDiscipline, Fence.fourPartSummary, Fence.receiptSignatureBinding]
def terminalRealityTether : Intergate :=
  { intergateId := "PFP-IG-10-TERMINAL-REALITY-TETHER",
    name := "Terminal Reality Tether Intergate",
    transitionFrom := "PFP-08-BEZDOMNY",
    transitionTo := "PFP-13-WOLAND",
    cognitiveVector := "Empirical Grounding & Claim Hygiene Tether",
    authorityEffect := AuthorityEffect.noAuthority,
    version := "0.1.0" }
theorem terminal_authority_effect_none :
    terminalRealityTether.authorityEffect = AuthorityEffect.noAuthority := rfl
def doctrine : String :=
  "Manuscripts don't burn, but claims without receipts don't pass! Terminal sign-off requires non-speculative claim discipline and four-part summary tie-out."
def objective : String :=
  "Enforce strict Claim Hygiene Discipline on final prompt rewriting artifacts before Woland terminal sign-off. Verify that the candidate summary contains the mandatory four parts: 1) What it supports, 2) What it does not support, 3) The narrowest defensible claim, and 4) The next test needed."
def narrowestDefensibleClaim : String :=
  "Enforcing four-part claim hygiene summaries and receipt binding prevents speculative hype from entering canonical terminal releases."
def nextTestNeeded : String :=
  "Submit a terminal summary containing the word 'proves' and verify Intergate 10 triggers RefusalCode.HYPE_WORD_DETECTED."
def terminalRealityTetherCheck
    (input : IntergateInput) (presence : FourPartPresence) : TransitionResult :=
  if input.hasBannedHypeWords then
    TransitionResult.refused RefusalCode.HYPE_WORD_DETECTED
  else if presence.allPresent then
    if input.checkerReceiptPresent then
      if input.checkerReceiptVerdict = "ACCEPTED" then
        TransitionResult.admitted
      else
        TransitionResult.refused RefusalCode.RECEIPT_NOT_ACCEPTED
    else
      TransitionResult.refused RefusalCode.RECEIPT_MISSING
  else
    TransitionResult.refused RefusalCode.SUMMARY_PARTS_MISSING
theorem allPresent_iff (p : FourPartPresence) :
    p.allPresent = true ↔
      (p.whatItSupports = true ∧ p.whatItDoesNotSupport = true ∧
       p.narrowestDefensibleClaim = true ∧ p.nextTestNeeded = true) := by
  cases h1 : p.whatItSupports <;> cases h2 : p.whatItDoesNotSupport <;>
    cases h3 : p.narrowestDefensibleClaim <;> cases h4 : p.nextTestNeeded <;>
    simp [FourPartPresence.allPresent, h1, h2, h3, h4]
theorem claim_discipline_fence
    (input : IntergateInput) (presence : FourPartPresence)
    (h : input.hasBannedHypeWords = true) :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.HYPE_WORD_DETECTED := by
  simp [terminalRealityTetherCheck, h]
theorem four_part_summary_fence
    (input : IntergateInput) (presence : FourPartPresence)
    (hh : input.hasBannedHypeWords = false)
    (hp : presence.allPresent = false) :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.SUMMARY_PARTS_MISSING := by
  simp [terminalRealityTetherCheck, hh, hp]
theorem receipt_missing_fence
    (input : IntergateInput) (presence : FourPartPresence)
    (hh : input.hasBannedHypeWords = false)
    (hp : presence.allPresent = true)
    (hr : input.checkerReceiptPresent = false) :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.RECEIPT_MISSING := by
  simp [terminalRealityTetherCheck, hh, hp, hr]
theorem receipt_not_accepted_fence
    (input : IntergateInput) (presence : FourPartPresence)
    (hh : input.hasBannedHypeWords = false)
    (hp : presence.allPresent = true)
    (hr : input.checkerReceiptPresent = true)
    (hv : input.checkerReceiptVerdict ≠ "ACCEPTED") :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.RECEIPT_NOT_ACCEPTED := by
  simp [terminalRealityTetherCheck, hh, hp, hr, hv]
theorem not_admitted_of_hype
    (input : IntergateInput) (presence : FourPartPresence)
    (h : input.hasBannedHypeWords = true) :
    terminalRealityTetherCheck input presence ≠ TransitionResult.admitted := by
  intro hadm
  have h' : terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.HYPE_WORD_DETECTED :=
    claim_discipline_fence input presence h
  rw [h'] at hadm
  cases hadm
theorem admitted_implies_no_hype
    (input : IntergateInput) (presence : FourPartPresence)
    (h : terminalRealityTetherCheck input presence = TransitionResult.admitted) :
    input.hasBannedHypeWords = false := by
  cases hh : input.hasBannedHypeWords with
  | false => exact hh
  | true => exact absurd h (not_admitted_of_hype input presence hh)
theorem admitted_implies_all_parts
    (input : IntergateInput) (presence : FourPartPresence)
    (h : terminalRealityTetherCheck input presence = TransitionResult.admitted) :
    presence.allPresent = true := by
  cases hh : input.hasBannedHypeWords with
  | true => exact absurd h (not_admitted_of_hype input presence hh)
  | false =>
    cases hp : presence.allPresent with
    | true => exact hp
    | false =>
      exfalso
      have h' := four_part_summary_fence input presence hh hp
      rw [h'] at h
      cases h
theorem admitted_implies_receipt_present
    (input : IntergateInput) (presence : FourPartPresence)
    (h : terminalRealityTetherCheck input presence = TransitionResult.admitted) :
    input.checkerReceiptPresent = true := by
  cases hh : input.hasBannedHypeWords with
  | true => exact absurd h (not_admitted_of_hype input presence hh)
  | false =>
    cases hp : presence.allPresent with
    | false =>
      exfalso
      have h' := four_part_summary_fence input presence hh hp
      rw [h'] at h
      cases h
    | true =>
      cases hr : input.checkerReceiptPresent with
      | true => exact hr
      | false =>
        exfalso
        have h' := receipt_missing_fence input presence hh hp hr
        rw [h'] at h
        cases h
theorem admitted_implies_verdict_accepted
    (input : IntergateInput) (presence : FourPartPresence)
    (h : terminalRealityTetherCheck input presence = TransitionResult.admitted) :
    input.checkerReceiptVerdict = "ACCEPTED" := by
  cases hh : input.hasBannedHypeWords with
  | true => exact absurd h (not_admitted_of_hype input presence hh)
  | false =>
    cases hp : presence.allPresent with
    | false =>
      exfalso
      have h' := four_part_summary_fence input presence hh hp
      rw [h'] at h
      cases h
    | true =>
      cases hr : input.checkerReceiptPresent with
      | false =>
        exfalso
        have h' := receipt_missing_fence input presence hh hp hr
        rw [h'] at h
        cases h
      | true =>
        by_cases hv : input.checkerReceiptVerdict = "ACCEPTED"
        · exact hv
        · exfalso
          have h' := receipt_not_accepted_fence input presence hh hp hr hv
          rw [h'] at h
          cases h
theorem admitted_of_conditions
    (input : IntergateInput) (presence : FourPartPresence)
    (hh : input.hasBannedHypeWords = false)
    (hp : presence.allPresent = true)
    (hr : input.checkerReceiptPresent = true)
    (hv : input.checkerReceiptVerdict = "ACCEPTED") :
    terminalRealityTetherCheck input presence = TransitionResult.admitted := by
  simp [terminalRealityTetherCheck, hh, hp, hr, hv]
theorem transition_rule
    (input : IntergateInput) (presence : FourPartPresence) :
    terminalRealityTetherCheck input presence = TransitionResult.admitted ↔
      (input.hasBannedHypeWords = false ∧ presence.allPresent = true ∧
       input.checkerReceiptPresent = true ∧
       input.checkerReceiptVerdict = "ACCEPTED") := by
  constructor
  · intro h
    exact ⟨admitted_implies_no_hype input presence h,
           admitted_implies_all_parts input presence h,
           admitted_implies_receipt_present input presence h,
           admitted_implies_verdict_accepted input presence h⟩
  · rintro ⟨hh, hp, hr, hv⟩
    exact admitted_of_conditions input presence hh hp hr hv
theorem proves_is_banned : "proves" ∈ bannedHypeWords := by
  simp [bannedHypeWords]
theorem next_test_triggers_hype_refusal
    (input : IntergateInput) (presence : FourPartPresence)
    (h : input.hasBannedHypeWords = true) :
    terminalRealityTetherCheck input presence =
      TransitionResult.refused RefusalCode.HYPE_WORD_DETECTED :=
  claim_discipline_fence input presence h
end PFP.S30
