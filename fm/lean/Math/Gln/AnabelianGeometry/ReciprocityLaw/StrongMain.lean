import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannExistence
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.DyadicMain
import Gln.AnabelianGeometry.ReciprocityLaw.Main
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Top
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.CurveBasic
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.Composition

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw

theorem Strong.curveOfNondegenerate : Strong.CurveOfNondegenerate :=
  Strong.curveOfNondegenerate_of_steps purity_and_riemann_hypothesis galoisSteps curveSteps Reduction.goodReduction_holds
    Prym.finiteRamification

theorem lawWithoutRamification : LawWithoutRamification :=
  Strong.lawWithoutRamification_of_steps purity_and_riemann_hypothesis galoisSteps curveSteps Strong.curveOfNondegenerate

theorem onePlaceCriterion : OnePlaceCriterion :=
  Strong.onePlaceCriterion_of_steps purity_and_riemann_hypothesis galoisSteps curveSteps Strong.curveOfNondegenerate
    (Cuts.nodalIsNotCurveAt Forms.Rigidity.riemannExistence Weights.fillingsExist)
    Strong.conj_mem_cuspidal_of_isCurve

theorem smoothOrNodal : SmoothOrNodal :=
  Strong.smoothOrNodal_of_steps purity_and_riemann_hypothesis curveSteps Strong.curveOfNondegenerate

theorem hodgeTateComplements : HodgeTateComplements :=
  Strong.hodgeTateComplements_of Strong.hodgeTateOfCurve
    (Strong.weightsOfLocalCurve Strong.hodgeTateOfCurve) Strong.nonempty_model_of_isCurve
    Strong.conj_mem_cuspidal_of_isCurve

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
