namespace FlowBandIntergate

noncomputable section

open Classical

attribute [local instance] Classical.propDecidable

/-- Metadata for the intergate, recording the transition it governs. -/
structure IntergateSpec where
  intergateId : String
  name : String
  transitionFrom : String
  transitionTo : String
  cognitiveVector : String
  authorityEffect : String
  version : String

/-- The declared identity of PFP-IG-01-FLOW-BAND. -/
def flowBandSpec : IntergateSpec :=
  { intergateId := "PFP-IG-01-FLOW-BAND",
    name := "Flow State Hysteresis Intergate (Challenge-Skill Alignment)",
    transitionFrom := "PFP-01-HELLA",
    transitionTo := "PFP-02-KOROVIEV",
    cognitiveVector := "Flow State & Adaptive Difficulty Hysteresis",
    authorityEffect := "None",
    version := "0.1.0" }

/-- Cited basis references for the intergate. -/
def oecogopsBasisRefs : List String :=
  [ "ADR-OE-DIALOGUE-PLAY-001:Axiom_A9",
    "basis_cognitive_science:flow_state_dynamics" ]

/-- The doctrine statement: flow is an operational condition, not proof of correctness. -/
def doctrine : String :=
  "Match challenge to demonstrated skill, provide clear proximal goals, shorten truthful feedback loops, and preserve intrinsic play. Flow is an operational condition between boredom and anxiety, not proof of correctness."

/-- The operational objective of the intergate. -/
def objective : String :=
  "Regulate the transition difficulty between Syntax Intake and Nocebo Plunge. Ensure that the incremental prompt complexity delta remains within the optimal operational band relative to model capacity."

/-- Input schema for a round of the flow-band intergate. -/
structure RoundInput where
  round_number : Int
  prompt_complexity_score : Float
  agent_capacity_score : Float
  feedback_loop_ms : Int

/-- The incremental prompt complexity delta. -/
def deltaC (r : RoundInput) : Float :=
  r.prompt_complexity_score

/-- The model capacity against which challenge is compared. -/
def capacity (r : RoundInput) : Float :=
  r.agent_capacity_score

/-- The challenge-to-capability ratio. -/
def ratio (r : RoundInput) : Float :=
  deltaC r / capacity r

/-- Lower edge of the optimal flow band. -/
def bandLower : Float :=
  (0.8 : Float)

/-- Upper edge of the optimal flow band. -/
def bandUpper : Float :=
  (1.2 : Float)

/-- A ratio lies in the optimal operational band. -/
def InOptimalBand (x : Float) : Prop :=
  bandLower ≤ x ∧ x ≤ bandUpper

/-- Stagnation: challenge is too low relative to capacity. -/
def BelowBand (x : Float) : Prop :=
  x < bandLower

/-- Overwhelm / paralysis: challenge is too high relative to capacity. -/
def AboveBand (x : Float) : Prop :=
  bandUpper < x

/-- A well-formed input has positive capacity and non-negative feedback latency. -/
def WellFormedInput (r : RoundInput) : Prop :=
  r.agent_capacity_score > (0.0 : Float) ∧ r.feedback_loop_ms ≥ 0

/-- Flow-state classification: stagnation, flow, or overwhelm. -/
inductive FlowState where
  | stagnation
  | flow
  | overwhelm
  deriving Repr, DecidableEq

/-- Classify a ratio into the three operational flow states. -/
def flowState (x : Float) : FlowState :=
  if BelowBand x then
    FlowState.stagnation
  else if AboveBand x then
    FlowState.overwhelm
  else
    FlowState.flow

/-- Transition decisions available to the intergate. -/
inductive TransitionDecision where
  | permitPassage
  | requestDifficultyLift
  | requestScaffoldingRetraction
  deriving Repr, DecidableEq

/-- Map a flow state to its regulatory response. -/
def transitionForState : FlowState → TransitionDecision
  | FlowState.stagnation => TransitionDecision.requestDifficultyLift
  | FlowState.flow => TransitionDecision.permitPassage
  | FlowState.overwhelm => TransitionDecision.requestScaffoldingRetraction

/-- The transition decision for a round input. -/
def decideTransition (r : RoundInput) : TransitionDecision :=
  transitionForState (flowState (ratio r))

/-- Playbook phases connected by this intergate. -/
inductive PlaybookPhase where
  | PFP_01_HELLA
  | PFP_02_KOROVIEV
  deriving Repr, DecidableEq

/-- Passage through the intergate, if permitted. -/
def advance (r : RoundInput) : Option PlaybookPhase :=
  match decideTransition r with
  | TransitionDecision.permitPassage => some PlaybookPhase.PFP_02_KOROVIEV
  | TransitionDecision.requestDifficultyLift => none
  | TransitionDecision.requestScaffoldingRetraction => none

/-- Refusal codes emitted by the fences. -/
inductive RefusalCode where
  | FLOW_STAGNATION_DETECTED
  | FLOW_OVERWHELM_DETECTED
  deriving Repr, DecidableEq

/-- Stagnation fence: two successive rounds below the band. -/
def StagnationFence (prev curr : RoundInput) : Prop :=
  BelowBand (ratio prev) ∧ BelowBand (ratio curr)

/-- Paralysis fence: a single round above the band. -/
def ParalysisFence (r : RoundInput) : Prop :=
  AboveBand (ratio r)

/-- The feedback-loop latency must remain strictly bounded. -/
def FeedbackLoopFence (maxLatencyMs : Int) (r : RoundInput) : Prop :=
  r.feedback_loop_ms < maxLatencyMs

/-- Refusal emitted by the stagnation fence. -/
def stagnationFenceRefusal (prev curr : RoundInput) : Option RefusalCode :=
  if StagnationFence prev curr then
    some RefusalCode.FLOW_STAGNATION_DETECTED
  else
    none

/-- Refusal emitted by the paralysis fence. -/
def paralysisFenceRefusal (r : RoundInput) : Option RefusalCode :=
  if ParalysisFence r then
    some RefusalCode.FLOW_OVERWHELM_DETECTED
  else
    none

/-- One-step refusal decision, ignoring the two-round stagnation history. -/
def fenceRefusal (r : RoundInput) : Option RefusalCode :=
  if BelowBand (ratio r) then
    some RefusalCode.FLOW_STAGNATION_DETECTED
  else if AboveBand (ratio r) then
    some RefusalCode.FLOW_OVERWHELM_DETECTED
  else
    none

/-- A hysteresis band is a non-degenerate interval. -/
def Hysteresis (lo hi : Float) : Prop :=
  lo < hi

/-- The ratio is complexity divided by capacity, definitionally. -/
theorem ratio_eq_complexity_over_capacity (r : RoundInput) :
    ratio r = r.prompt_complexity_score / r.agent_capacity_score := by
  rfl

/-- The optimal band is non-degenerate, giving hysteresis width. -/
theorem optimal_band_hysteresis :
    Hysteresis bandLower bandUpper := by
  sorry

/-- Every ratio falls into one of the three flow regions. -/
theorem flow_state_trichotomy (x : Float) :
    BelowBand x ∨ InOptimalBand x ∨ AboveBand x := by
  sorry

/-- Any ratio in the optimal band is classified as flow. -/
theorem optimal_band_implies_flow (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    flowState (ratio r) = FlowState.flow := by
  sorry

/-- A ratio in the optimal band permits passage to PFP-02-KOROVIEV. -/
theorem optimal_band_yields_passage (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    decideTransition r = TransitionDecision.permitPassage := by
  sorry

/-- A ratio below the band requests a progressive difficulty lift. -/
theorem below_band_requests_lift (r : RoundInput)
    (h : BelowBand (ratio r)) :
    decideTransition r = TransitionDecision.requestDifficultyLift := by
  sorry

/-- A ratio above the band requests faded scaffolding retraction. -/
theorem above_band_requests_retraction (r : RoundInput)
    (h : AboveBand (ratio r)) :
    decideTransition r = TransitionDecision.requestScaffoldingRetraction := by
  sorry

/-- Passage is permitted only when the ratio is inside the optimal band. -/
theorem passage_implies_optimal_band (r : RoundInput)
    (h : decideTransition r = TransitionDecision.permitPassage) :
    InOptimalBand (ratio r) := by
  sorry

/-- Inside the optimal band the intergate emits no refusal code. -/
theorem optimal_band_no_refusal (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    fenceRefusal r = none := by
  sorry

/-- A stagnation fence across two rounds emits the stagnation refusal. -/
theorem stagnation_fence_emits_refusal (prev curr : RoundInput)
    (h : StagnationFence prev curr) :
    stagnationFenceRefusal prev curr =
      some RefusalCode.FLOW_STAGNATION_DETECTED := by
  sorry

/-- A paralysis fence emits the overwhelm refusal. -/
theorem paralysis_fence_emits_refusal (r : RoundInput)
    (h : ParalysisFence r) :
    paralysisFenceRefusal r =
      some RefusalCode.FLOW_OVERWHELM_DETECTED := by
  sorry

/-- The feedback-loop fence enforces a strict upper latency bound. -/
theorem feedback_loop_fence_excludes_latency
    (maxLatencyMs : Int) (r : RoundInput)
    (h : FeedbackLoopFence maxLatencyMs r) :
    r.feedback_loop_ms < maxLatencyMs := by
  exact h

/-- Flow is an operational condition, not a correctness claim: within the band,
    neither stagnation nor overwhelm is present. -/
theorem narrowest_defensible_claim (r : RoundInput)
    (h : flowState (ratio r) = FlowState.flow) :
    ¬ BelowBand (ratio r) ∧ ¬ AboveBand (ratio r) := by
  sorry

/-- Inside the band the intergate advances to PFP-02-KOROVIEV. -/
theorem optimal_band_advances (r : RoundInput)
    (h : InOptimalBand (ratio r)) :
    advance r = some PlaybookPhase.PFP_02_KOROVIEV := by
  sorry

/-- Outside the band the intergate blocks advancement. -/
theorem nonoptimal_blocks_advance (r : RoundInput)
    (h : ¬ InOptimalBand (ratio r)) :
    advance r = none := by
  sorry

/-- Synthetic prompt-complexity sweeps are expected to exercise every flow state. -/
theorem sweep_hits_all_states (f : Float → RoundInput)
    (hlo : BelowBand (ratio (f (0.2 : Float))))
    (hmid : InOptimalBand (ratio (f (1.0 : Float))))
    (hhi : AboveBand (ratio (f (2.0 : Float)))) :
    flowState (ratio (f (0.2 : Float))) = FlowState.stagnation ∧
    flowState (ratio (f (1.0 : Float))) = FlowState.flow ∧
    flowState (ratio (f (2.0 : Float))) = FlowState.overwhelm := by
  sorry

end

end FlowBandIntergate
