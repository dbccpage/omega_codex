import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Main
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction

theorem goodReduction_holds : Step.GoodReduction :=
  goodReduction SectionsAndComplements.Jac.Main.classGroupLocal_holds

theorem compatibleOfCurve_holds (base : Step.BaseChange) : Step.CompatibleOfCurve :=
  compatibleOfCurve SectionsAndComplements.Jac.Main.classGroupLocal_holds SectionsAndComplements.Jac.Main.classGroupGlobal_holds base

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
