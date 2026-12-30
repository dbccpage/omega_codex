import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobalMain
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym

theorem finiteRamification : FiniteRamification :=
  finiteRamification_of galoisSteps.density Step.chebotarev galoisSteps.abelianOfWeil
    SectionsAndComplements.Jac.Main.classGroupLocal_holds
    (Motives.rationalCombination Jacobians.quotientOfJacobian_holds SectionsAndComplements.Jac.faltingsHolds SectionsAndComplements.Jac.weil)
    Jacobians.classGroups_semisimple Jacobians.classGroups_tate

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
