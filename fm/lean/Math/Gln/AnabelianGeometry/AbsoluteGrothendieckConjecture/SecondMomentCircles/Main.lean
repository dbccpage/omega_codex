import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Lemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.Assembly

namespace AbsoluteGrothendieck.SecondMomentDistributions
variable (p : ℕ) [Fact p.Prime]

theorem picardReductionImplication_holds : SecondMomentOnCircles p :=
  AbsoluteGrothendieck.SecondMomentDistributions.MM.Top_thm (p := p) (groupTwoEigenformLemma_holds p) (AbsoluteGrothendieck.SecondMomentDistributions.U.u_U1_thm (p := p))

theorem secondMomentProPSurfaceGroup_holds : SecondMomentProPSurfaceGroup p :=
  AbsoluteGrothendieck.SecondMomentDistributions.MM.Top'_of (p := p) (picardReductionImplication_holds p) (surfaceGroupSecondMoment_holds p)

end AbsoluteGrothendieck.SecondMomentDistributions
