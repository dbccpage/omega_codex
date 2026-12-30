import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Main
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.AbelianWeightsUnconditional

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights

theorem curveOfAbelianPrimes (density : Step.Density) (pure : Step.AbelianPure)
    (curves : Step.AbelianFromCurves) (curve : Step.CurveOfAbelian) : CurveOfAbelianPrimes :=
  curveOfAbelianPrimes_of density curve curves localBasics curveOfFillings fillingsInherit
    (curveAtWeights pure) localOfCurves

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
