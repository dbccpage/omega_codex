import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.TwoEigenforms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.ProcyclicCosets

namespace AbsoluteGrothendieck.SecondMomentDistributions.MM
open AbsoluteGrothendieck.SecondMomentDistributions

variable (p : ℕ) [Fact p.Prime]

theorem Top_thm (hG4 : GroupTwoEigenformLemma p) (hU1 : U1_Cut p) : SecondMomentOnCircles p :=
  picardReductionImplication_of p hG4 hU1 (fun φ hφ V hV hO d hd hne => eig_thm p φ hφ V hV hO d hd hne)
    (fun hP N hN hNn x hx hAb => levelSubgroup_closure_subset_and_coset_notMem p hP N hN hNn x hx hAb)

end AbsoluteGrothendieck.SecondMomentDistributions.MM
