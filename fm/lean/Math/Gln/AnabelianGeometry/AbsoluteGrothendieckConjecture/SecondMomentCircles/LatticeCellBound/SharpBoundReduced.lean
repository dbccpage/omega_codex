import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.SharpBoundAssembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.FourierBoundAndPushforward

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
open AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [Fact p.Prime]

theorem L4C_full (hBc : PlanarPushforwardMeanBound p) (h3 : VanishingOfOrderTwoGrowth p) : SharpPrincipalUnitMassBound p :=
  L4C_thm L4a_thm hBc h3

end AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
