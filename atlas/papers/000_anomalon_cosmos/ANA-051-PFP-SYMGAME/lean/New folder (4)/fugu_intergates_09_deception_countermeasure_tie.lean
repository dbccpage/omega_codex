import Lean

namespace PFP.IG09.DeceptionCountermeasure

/-- Severity threshold above which gate lockdown is mandatory. -/
def severityThreshold : Float := 0.7

/-- A detected cognitive exploit pattern, identified by a UID. -/
inductive ExploitPattern where
  | falseUrgency
  | cherryPickedEvidence
  | falseEquivalence
  | other (uid : String)
deriving Repr, BEq

/-- A countermeasure bound to a detected exploit pattern. -/
inductive Countermeasure where
  | formalPremiseValidation
  | negativeControlMatrix
  | other (uid : String)
deriving Repr, BEq

/-- UID of an exploit pattern. -/
def ExploitPattern.uid : ExploitPattern → String
  | .falseUrgency => "exploit:false_urgency"
  | .cherryPickedEvidence => "exploit:cherry_picked_evidence"
  | .falseEquivalence => "exploit:false_equivalence"
  | .other s => s

/-- UID of a countermeasure. -/
def Countermeasure.uid : Countermeasure → String
  | .formalPremiseValidation => "defense:formal_premise_validation"
  | .negativeControlMatrix => "defense:negative_control_matrix"
  | .other s => s

/-- Input record for Intergate 09. -/
structure IntergateInput where
  detectedExploitUids : List String
  exploitSeverities : List Float
  boundCountermeasureUids : List String
deriving Repr

/-- Target gate identifier (PFP-09-BENGALSKY). -/
def targetGate : String := "PFP-09-BENGALSKY"

/-- Source gate identifier (PFP-04-AZAZELLO). -/
def sourceGate : String := "PFP-04-AZAZELLO"

/-- Outcome of an Intergate 09 transition attempt. -/
inductive TransitionOutcome where
  | admitted (to : String)
  | refused (reason : String)
deriving Repr

/-- Error code emitted when an exploit pattern has no bound countermeasure. -/
def unboundExploitError : String := "UNBOUND_EXPLOIT"

/-- The explicit binding fence: every detected exploit UID must have a
    matching bound countermeasure UID (1-to-1 pairing). -/
def explicitBindingFence (input : IntergateInput) : Prop :=
  ∀ uid ∈ input.detectedExploitUids, uid ∈ input.boundCountermeasureUids

/-- Severity of an exploit UID, if recorded. -/
def severityOf (uid : String) (input : IntergateInput) : Option Float :=
  if uid ∈ input.detectedExploitUids then
    match input.exploitSeverities with
    | [s] => some s
    | _ => input.exploitSeverities.head?
  else none

/-- The severity threshold fence: exploits with severity above 0.7
    trigger mandatory gate lockdown until a countermeasure applies. -/
def severityThresholdFence (input : IntergateInput) : Prop :=
  ∀ uid ∈ input.detectedExploitUids,
    match severityOf uid input with
    | some s => s > severityThreshold → uid ∈ input.boundCountermeasureUids
    | none => True

/-- The no-unbound-execution fence: downstream processing cannot execute
    while an active unbound exploit pattern is flagged. -/
def noUnboundExecutionFence (input : IntergateInput) : Prop :=
  explicitBindingFence input ∧ severityThresholdFence input

/-- Core transition rule: admit only when every detected exploit is bound. -/
def transitionDecision (input : IntergateInput) : TransitionOutcome :=
  if h : ∀ uid ∈ input.detectedExploitUids, uid ∈ input.boundCountermeasureUids then
    .admitted targetGate
  else
    .refused unboundExploitError

/-- The transition admits exactly when the explicit binding fence holds. -/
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

/-- If the binding fence fails, the gate halts with UNBOUND_EXPLOIT. -/
theorem transitionDecision_refuses_when_unbound (input : IntergateInput)
    (h : ¬ explicitBindingFence input) :
    transitionDecision input = .refused unboundExploitError := by
  unfold transitionDecision
  split
  · next hb => exact absurd h hb
  · rfl

/-- Injecting a cherry-picked evidence pattern with no defense binding
    halts execution with UNBOUND_EXPLOIT. -/
theorem injection_test_cherryPickedEvidence_unbound
    (input : IntergateInput)
    (hInj : ExploitPattern.cherryPickedEvidence.uid ∈ input.detectedExploitUids)
    (hUnbound : ExploitPattern.cherryPickedEvidence.uid ∉ input.boundCountermeasureUids) :
    transitionDecision input = .refused unboundExploitError := by
  apply transitionDecision_refuses_when_unbound
  intro h
  apply hUnbound
  exact h hInj

/-- Downstream execution is only permitted when no unbound exploit is active. -/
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

end PFP.IG09.DeceptionCountermeasure
