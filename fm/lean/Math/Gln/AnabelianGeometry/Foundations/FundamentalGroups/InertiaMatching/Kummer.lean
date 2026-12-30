import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.KummerRootMoved
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.KummerRootExists

noncomputable section

namespace PadicSections
namespace G

theorem kummerStabilizerNonInertiaElement_of_ap (hAp : LayerTwoPlaceApproximation) : KummerStabilizerNonInertiaElement :=
  kummerStabilizerNonInertiaElement_of hAp towerPrimeRootExists_holds ramifiedRootMoved_holds

end G
end PadicSections

end
