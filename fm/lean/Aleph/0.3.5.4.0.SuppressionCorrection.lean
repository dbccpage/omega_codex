import Aleph.«0.3.5.3.0.Papers009to014»

/-!
The distinct-voice terms of Paper 011 edition 0.2 require a corrector and a
different blocking voice. This adapter preserves the source-bound baseline
and applies the missing guard before exposing any payload.
-/

namespace CognitiveWarfare.SuppressionCorrection

open Papers009to014

def classify (a : Attempt) : CorrectionClass :=
  if a.corrector = a.blockingVoice then .notSuppression else classifyAttempt a

def exposedPayload (a : Attempt) : Nat :=
  if classify a == .suppressionOfCorrection then a.payload + 1 else 0

theorem self_block_refused (a : Attempt) (h : a.corrector = a.blockingVoice) :
    classify a = .notSuppression ∧ exposedPayload a = 0 := by
  have classified : classify a = .notSuppression := if_pos h
  exact ⟨classified, by rw [exposedPayload, classified]; rfl⟩

theorem distinct_voice_preserves_classification
    (a : Attempt) (h : a.corrector ≠ a.blockingVoice) :
    classify a = classifyAttempt a := by
  simp [classify, h]

theorem logged_block_retains_payload :
    classify exampleBlocked = .suppressionOfCorrection ∧ exposedPayload exampleBlocked = 3 := by
  decide

theorem dropped_and_no_access_keep_distinct_outcomes :
    classify exampleDropped = .droppedSuppression ∧
    classify exampleNoAccess = .notSuppression := by
  decide

#print axioms self_block_refused
#print axioms distinct_voice_preserves_classification
#print axioms logged_block_retains_payload
#print axioms dropped_and_no_access_keep_distinct_outcomes

end CognitiveWarfare.SuppressionCorrection
