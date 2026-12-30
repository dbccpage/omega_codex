import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Units
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageLimitDictionary
open ArtinAllFields
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E}

theorem lower_recCl₂ {S T : F.Lev} (le : S ≤ T) (x : F.IdeleSequence) :
    Fld.Lev.lower le (T.recCl x) = S.recCl x := by
  obtain ⟨g, e, -⟩ := Fld.exists_artin (F := F) x
  rw [e, e]; exact congrArg S.toCl (Subtype.ext (by simp))

end ArtinAllFieldsProofs.StageLimitDictionary
