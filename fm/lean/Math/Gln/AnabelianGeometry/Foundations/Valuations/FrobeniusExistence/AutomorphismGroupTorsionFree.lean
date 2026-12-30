import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses
import Gln.AnabelianGeometry.Foundations.FieldTheory.TorsionFreeGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.IsFunctionField

noncomputable section

namespace PadicSections
namespace G

theorem ratFuncGaloisGroupTorsionFree_holds : RatFuncGaloisGroupTorsionFree := by
  intro p _ g n hn hgn
  have hS : IsFiniteFunctionFieldSetting p (ZMod p) (RatFunc (ZMod p)) (HE.RatFuncZModClosure p) :=
    ⟨Fact.out, inferInstance, inferInstance, ratFunc_isFunctionField p, inferInstance⟩
  exact closure_aut_torsion_free p (ZMod p) (RatFunc (ZMod p)) (HE.RatFuncZModClosure p) hS g n hn hgn

end G
end PadicSections

end
