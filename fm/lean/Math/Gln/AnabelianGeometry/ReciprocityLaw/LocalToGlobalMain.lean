import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Unconditional
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Unconditional
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Main
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.CurveOfLayers
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Unconditional

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem curveOfAbelian : Step.CurveOfAbelian :=
  curveOfAbelian_of layersExist galoisSteps.density Step.abelianPure Step.abelianCompanion
    Reduction.goodReduction_holds
    (Motives.curveOfLayers galoisSteps.density Step.chebotarev Jacobians.quotientOfJacobian_holds
      SectionsAndComplements.Jac.faltingsHolds SectionsAndComplements.Jac.weil Jacobians.classGroups_semisimple Jacobians.classGroups_tate)

theorem localToGlobal : LocalToGlobal :=
  localToGlobal_of galoisSteps.density galoisSteps.abelianOfWeil Reduction.goodReduction_holds
    curveOfAbelian

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
