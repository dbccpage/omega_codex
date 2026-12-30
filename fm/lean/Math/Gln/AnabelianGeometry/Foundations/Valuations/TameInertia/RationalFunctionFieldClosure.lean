import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.TameInertiaReduction
import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.IsFunctionField

namespace PadicSections
namespace G

theorem ratFuncProRFixesAtMostOnePlace_holds : RatFuncProRFixesAtMostOnePlace := by
  intro p _ r hr hrp
  exact proPrime_fixes_at_most_one_place p (ZMod p) (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))
    (isFiniteFunctionFieldSetting_closure p (ZMod p) (Fact.out) inferInstance inferInstance (ratFunc_isFunctionField p)) r hr hrp

end G
end PadicSections
