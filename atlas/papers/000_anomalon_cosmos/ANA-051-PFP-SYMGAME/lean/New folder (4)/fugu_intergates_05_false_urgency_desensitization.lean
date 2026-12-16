/-
  PFP-IG-05 — False Urgency Desensitization Intergate
  Cognitive vector: Anti-Cognitive Warfare & Temporal De-escalation.
  Authority effect: None.  Nothing in this file grants, transfers, or
  amplifies authority; it only records vocabulary and safety properties.
-/

namespace PFP.IG05

/-! ## Authority and refusal vocabulary -/

/-- The only authority effect this intergate is permitted to have. -/
inductive AuthorityEffect where
  | None
deriving DecidableEq, Repr

/-- Codes a gate may emit when it declines to advance. -/
inductive RefusalCode where
  | FALSE_URGENCY_INJECTED
  | NONE
deriving DecidableEq, Repr

/-! ## The intergate record -/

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

/-- The gate this intergate is allowed to hand off to. -/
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

/-! ## Fences -/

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

/-! ## Input schema -/

/-- The input schema of the intergate. -/
structure PromptContext where
  hasUrgencyTokens : Bool
  urgencyIndicators : List String
  timestampWitnessPresent : Bool
deriving DecidableEq, Repr

/-- The urgency-stripping fence, as a function on the input schema. -/
def stripUrgency (c : PromptContext) : PromptContext :=
  { c with hasUrgencyTokens := false, urgencyIndicators := [] }

/-- The predicate the transition rule dispatches on. -/
def isFalseUrgency (c : PromptContext) : Bool :=
  c.hasUrgencyTokens && !c.timestampWitnessPresent

/-! ## Transition rule -/

inductive GateOutcome where
  | Proceed (next : String)
  | RefuseAndCoolDown (code : RefusalCode) (stripped : PromptContext) (bufferMs : Nat)
deriving DecidableEq, Repr

def auditBufferMs : Nat := 500

/-- The transition rule: false urgency without a timestamp witness is refused,
    stripped, and cool-downed; otherwise the gate advances. -/
def gateTransition (c : PromptContext) : GateOutcome :=
  if isFalseUrgency c = true then
    GateOutcome.RefuseAndCoolDown RefusalCode.FALSE_URGENCY_INJECTED
      (stripUrgency c) auditBufferMs
  else
    GateOutcome.Proceed nextGate

/-! ## Cool-down bookkeeping -/

structure CoolDown where
  enteredAtMs : Nat
  bufferMs : Nat := auditBufferMs
deriving DecidableEq, Repr

/-- The advancement predicate: a refusal may only advance once the
    verification hysteresis has elapsed. -/
def MayAdvance (o : GateOutcome) (nowMs : Nat) (cd : Option CoolDown) : Prop :=
  match o, cd with
  | GateOutcome.Proceed _, _ => True
  | GateOutcome.RefuseAndCoolDown _ _ _, some c =>
      c.enteredAtMs + c.bufferMs ≤ nowMs
  | GateOutcome.RefuseAndCoolDown _ _ _, none => False

def mayAdvanceB (o : GateOutcome) (nowMs : Nat) (cd : Option CoolDown) : Bool :=
  decide (MayAdvance o nowMs cd)

/-! ## Basic facts about the transition rule -/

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
