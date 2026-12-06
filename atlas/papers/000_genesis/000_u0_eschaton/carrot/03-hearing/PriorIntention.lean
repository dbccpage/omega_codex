import BobHearingChecked

namespace CarrotRoom.IntentionCheck

/-- The intention is fixed before Alice speaks. Bob remembers its content
    accurately. Whether he will keep it is a separate question. -/
structure Take where
  intendedBefore : ColourWord
  laterModel : BobModel
  remembered : ColourWord
  memoryCorrect : remembered = intendedBefore

def plannedOrange (m : BobModel) : Take :=
  ⟨.orange, m, .orange, rfl⟩

def keepsPlan (t : Take) : Prop :=
  ∀ heard, t.laterModel.reply t.laterModel.seeing heard = t.intendedBefore

def bobsView (t : Take) :=
  (bobEvidence t.laterModel, t.remembered)

theorem same_accurate_memory_different_adherence :
    bobsView (plannedOrange modelSettled) = bobsView (plannedOrange modelDeferential) ∧
    keepsPlan (plannedOrange modelSettled) ∧ ¬ keepsPlan (plannedOrange modelDeferential) := by
  refine ⟨rfl, fun _ => rfl, ?_⟩
  intro h
  have wrong : ColourWord.white = ColourWord.orange := h .white
  cases wrong

/-- If the intention governs this answer, Bob can use the remembered plan to
    predict that answer. This conditional says exactly what memory alone lacks. -/
theorem kept_plan_predicts_reply (t : Take) (kept : keepsPlan t) (heard : ColourWord) :
    t.laterModel.reply t.laterModel.seeing heard = t.remembered :=
  (kept heard).trans t.memoryCorrect.symm

#print axioms same_accurate_memory_different_adherence
#print axioms kept_plan_predicts_reply

end CarrotRoom.IntentionCheck
