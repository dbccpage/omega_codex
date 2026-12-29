import Aleph.«0.0.2.5.3.Reflective»
import Computation.ReachCertificate

/-!
# The image of the reach certificate checker

AuthorityEffect: None.

The two verdicts use an accepted checked word and a refused word with a
different requested target.
-/

set_option autoImplicit false

namespace Aleph.Unpointed.Reflective

open OmegaCodex.Computation.ReachCertificate
  (Word checkWord encodeInput swapRules swap_input_word swap_input_word_accepted wrong_target_refused)

def accepted : Word := encodeInput swapRules [1, 2, 2] [2, 2, 1] [(0, 0), (0, 1)]
def refused : Word := encodeInput swapRules [1, 2, 2] [2, 1, 2] [(0, 0), (0, 1)]

theorem checker_accepts : checkWord accepted = true :=
  (congrArg checkWord swap_input_word).trans swap_input_word_accepted

theorem checker_refuses : checkWord refused = false :=
  (OmegaCodex.Computation.ReachCertificate.checkWord_encodeInput _ _ _ _).trans wrong_target_refused

theorem checker_onto : Function.Surjective checkWord := by
  intro b
  cases b
  · exact ⟨refused, checker_refuses⟩
  · exact ⟨accepted, checker_accepts⟩

theorem checker_image_iso : IsIso (verdictImageModel checker_onto) boolModel :=
  verdict_image_iso checker_onto

theorem checker_distinguishes_inputs : checkWord accepted ≠ checkWord refused := by
  rw [checker_accepts, checker_refuses]
  decide

end Aleph.Unpointed.Reflective

/-! ## Public theorem axiom census -/

#print axioms Aleph.Unpointed.Reflective.checker_accepts
#print axioms Aleph.Unpointed.Reflective.checker_distinguishes_inputs
#print axioms Aleph.Unpointed.Reflective.checker_image_iso
#print axioms Aleph.Unpointed.Reflective.checker_onto
#print axioms Aleph.Unpointed.Reflective.checker_refuses
