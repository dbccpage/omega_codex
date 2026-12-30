import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingCurve
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingLayers
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalWeights
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlace
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.VanishingCycle
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FinitelyManyNodalPlaces
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.BothWeights
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurveWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights

theorem curveAtWeights (pure : Step.AbelianPure) : CurveAtWeights :=
  curveAtWeights_of AbsoluteGrothendieck.WeakMarkings.smoothXorGraphFromWeights_holds localBasics curveOfSmooth
    (finitelyManyNodal localBasics vanishingCycle) pure

theorem curveOfWeights (density : Step.Density) (pure : Step.AbelianPure)
    (curve : Step.CurveOfAbelian) : Step.CurveOfWeights :=
  curveOfWeights_of density curve curveOfFillings fillingsInherit (curveAtWeights pure)
    localOfWeights

theorem weightsOfCurve (density : Step.Density) (chebotarev : Step.Chebotarev)
    (compatible : Step.CompatibleOfCurve) (sum : DeRham.HomologyIsSum)
    (weights : ConstituentsAreHodgeTate) : Step.WeightsOfCurve :=
  weightsOfCurve_of compatible (formsOfCurve_of sum weights) (bothWeights chebotarev density)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
