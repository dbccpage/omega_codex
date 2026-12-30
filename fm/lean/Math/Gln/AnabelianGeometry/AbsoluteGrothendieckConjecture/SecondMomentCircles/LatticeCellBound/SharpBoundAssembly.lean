import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.SharpBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LevelSeparationConsequences

namespace AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
open AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [Fact p.Prime]

theorem L4c_closed (h3 : VanishingOfOrderTwoGrowth p) : BoundFromPushforwardBound p :=
  L4c_thm h3 (AbsoluteGrothendieck.SecondMomentDistributions.D.vanishingOfLocalVanishing_holds (p := p)) (AbsoluteGrothendieck.SecondMomentDistributions.U.formUniqueness_holds₂ (p := p))
    (AbsoluteGrothendieck.SecondMomentDistributions.U.u_U1_thm (p := p)) (AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums.freeOrbitSumBound_holds (p := p))

theorem L4C_thm (hA : PushforwardRationalBounded p) (hBc : PlanarPushforwardMeanBound p) (h3 : VanishingOfOrderTwoGrowth p) : SharpPrincipalUnitMassBound p :=
  L4C_of hA hBc (L4c_closed h3) (AbsoluteGrothendieck.SecondMomentDistributions.radonProductBound_holds p) (AbsoluteGrothendieck.SecondMomentDistributions.D.existsClopenIndicator_holds (p := p))

end AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
