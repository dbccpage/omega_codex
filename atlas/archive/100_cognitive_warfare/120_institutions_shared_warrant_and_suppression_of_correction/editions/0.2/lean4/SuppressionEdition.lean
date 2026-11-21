/-!
# SuppressionEdition (Paper 011, edition 0.2, 2026-11-15)

A correction attempt by a listed voice that has write access, and that a second
listed voice blocks, is `suppressionOfCorrection` when the attempt is appended.
The same attempt with the log bit off is not recoverable by a later observer.
The class does not read whether the incumbent claim was false. Five voices
are the indices `0` through `4`.

This module does not replace `InstitutionalCorrection.lean`. Draft 0.1 keeps
its 9 theorems. Lean 4.35.0. No Mathlib, no custom axioms, no `sorry`,
no `native_decide`.
-/

set_option autoImplicit false

namespace SuppressionEdition

inductive CorrectionClass where
  | suppressionOfCorrection
  | droppedSuppression
  | notSuppression
  deriving DecidableEq, Repr

structure Attempt where
  corrector : Nat
  blockingVoice : Nat
  writeAccess : Bool
  blocked : Bool
  logged : Bool
  payload : Nat
  contentFalse : Bool
  ts : Nat
  deriving DecidableEq, Repr

def voices : List Nat := [0, 1, 2, 3, 4]

def isListed (n : Nat) : Bool :=
  n == 0 || n == 1 || n == 2 || n == 3 || n == 4

def suppression (a : Attempt) : Bool :=
  a.writeAccess && a.blocked && isListed a.corrector && isListed a.blockingVoice

def classify (a : Attempt) : CorrectionClass :=
  if suppression a && a.logged then
    .suppressionOfCorrection
  else if suppression a then
    .droppedSuppression
  else
    .notSuppression

/-- `0` means the later observer has no payload. A stored correction uses its index `+ 1`. -/
def exposedPayload (a : Attempt) : Nat :=
  if classify a == .suppressionOfCorrection then a.payload + 1 else 0

def exampleBlocked : Attempt := ⟨1, 0, true, true, true, 2, false, 3⟩

def exampleDropped : Attempt :=
  { exampleBlocked with logged := false }

def exampleNoAccess : Attempt :=
  { exampleBlocked with writeAccess := false }

def exampleUnblocked : Attempt :=
  { exampleBlocked with blocked := false }

def exampleOutsider : Attempt :=
  { exampleBlocked with corrector := 7 }

theorem five_voices_are_listed :
    voices = [0, 1, 2, 3, 4] ∧
    isListed 0 = true ∧ isListed 1 = true ∧ isListed 2 = true ∧
    isListed 3 = true ∧ isListed 4 = true ∧ isListed 5 = false := by
  decide

theorem logged_block_is_recoverable :
    classify exampleBlocked = .suppressionOfCorrection ∧
    exposedPayload exampleBlocked = 3 := by
  decide

theorem dropped_block_is_not_recoverable :
    classify exampleDropped = .droppedSuppression ∧
    exposedPayload exampleDropped = 0 := by
  decide

theorem later_observer_payload_is_none_when_dropped :
    exposedPayload exampleDropped = 0 := by
  decide

theorem missing_write_access_is_not_suppression :
    classify exampleNoAccess = .notSuppression := by
  decide

theorem unblocked_writer_is_not_suppression :
    classify exampleUnblocked = .notSuppression := by
  decide

theorem outsider_is_not_suppression :
    classify exampleOutsider = .notSuppression := by
  decide

theorem suppression_is_distinct_from_other_failure_names :
    classify exampleBlocked = .suppressionOfCorrection ∧
    classify exampleBlocked ≠ .droppedSuppression ∧
    classify exampleBlocked ≠ .notSuppression := by
  decide

def classAt (payload : Nat) (contentFalse : Bool) : CorrectionClass :=
  classify { exampleBlocked with payload := payload, contentFalse := contentFalse }

/-- Frankfurtian indifference: the class does not read the content-false bit or the payload. -/
theorem payload_does_not_change_suppression_class :
    classAt 0 false = .suppressionOfCorrection ∧
    classAt 0 true = .suppressionOfCorrection ∧
    classAt 1 false = .suppressionOfCorrection ∧
    classAt 1 true = .suppressionOfCorrection ∧
    classAt 2 false = .suppressionOfCorrection ∧
    classAt 2 true = .suppressionOfCorrection ∧
    classAt 3 false = .suppressionOfCorrection ∧
    classAt 3 true = .suppressionOfCorrection := by
  decide

theorem frankfurt_block_needs_no_false_content :
    exampleBlocked.contentFalse = false ∧
    classify exampleBlocked = .suppressionOfCorrection := by
  decide

#print axioms five_voices_are_listed
#print axioms logged_block_is_recoverable
#print axioms dropped_block_is_not_recoverable
#print axioms later_observer_payload_is_none_when_dropped
#print axioms missing_write_access_is_not_suppression
#print axioms unblocked_writer_is_not_suppression
#print axioms outsider_is_not_suppression
#print axioms suppression_is_distinct_from_other_failure_names
#print axioms payload_does_not_change_suppression_class
#print axioms frankfurt_block_needs_no_false_content

end SuppressionEdition
