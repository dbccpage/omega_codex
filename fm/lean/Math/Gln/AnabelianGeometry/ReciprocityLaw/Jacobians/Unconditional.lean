import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Faltings
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Main
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians

theorem classGroups_semisimple : ProPGrothendieck.FW.F1 :=
  (faltings_classGroups SectionsAndComplements.Jac.Main.jacobianExists_holds SectionsAndComplements.Jac.faltingsHolds).1

theorem classGroups_tate : ProPGrothendieck.FW.F2 :=
  (faltings_classGroups SectionsAndComplements.Jac.Main.jacobianExists_holds SectionsAndComplements.Jac.faltingsHolds).2

theorem quotientOfJacobian_holds : Motives.QuotientOfJacobian :=
  quotientOfJacobian SectionsAndComplements.Jac.Main.jacobianExists_holds SectionsAndComplements.Jac.faltingsHolds SectionsAndComplements.Jac.ontoSimple

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
