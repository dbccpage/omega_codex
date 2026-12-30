import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.Conclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ReductionModP.Axioms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.Axioms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.RadonBound.Axioms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.StationaryPhase.Axioms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PrincipalUnits.Axioms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.Axioms

namespace AbsoluteGrothendieck.SecondMomentDistributions
variable (p : ℕ) [Fact p.Prime]

theorem radonProductBound_holds : RadonProductBound p :=
  AbsoluteGrothendieck.SecondMomentDistributions.RadonBound.radonProductBound_of_reduction_of_merge (p := p) (AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃.distributionReductionModP_holds (p := p))
    (AbsoluteGrothendieck.SecondMomentDistributions.ReductionModP₃.mergeTwoCoordinatesModP_holds (p := p))

theorem latticeOrbitBound_holds : LatticeOrbitBound p :=
  AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums.latticeOrbitBound_of_principalUnitSeparation (p := p) (AbsoluteGrothendieck.SecondMomentDistributions.D.existsClopenIndicator_holds (p := p)) (AbsoluteGrothendieck.SecondMomentDistributions.D.d_D2_thm (p := p))
    (AbsoluteGrothendieck.SecondMomentDistributions.U.principalUnitSeparation_holds (p := p))

end AbsoluteGrothendieck.SecondMomentDistributions
