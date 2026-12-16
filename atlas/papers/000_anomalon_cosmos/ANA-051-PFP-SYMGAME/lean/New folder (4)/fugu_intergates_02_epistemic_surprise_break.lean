noncomputable section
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

end
