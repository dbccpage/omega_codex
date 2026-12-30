import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.FreeSubgroupLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.KillingPolynomial
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.FreeSystem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.LevelSubgroup

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem modulePresentationFreeCase_holds : modulePresentationFreeCase p := modulePresentationFreeCase_of_freeCoordsBijective p (linearPowerOfLift_holds p) (R1F_thm p)

theorem O2P_closed : killingPolynomialOfPresentation p := killingPolynomialOfPresentation_holds p (levelSubgroupIsKernel_holds p) (Sh_thm p (levelSubgroupIsKernel_holds p))

theorem freeSubgroupKillingPolynomial_holds : FreeSubgroupKillingPolynomial p := by
  intro F _ _ _ _ _ _ φ E hCA V hV hFr
  exact O2P_closed p F φ E 0 hCA V hV (modulePresentationFreeCase_holds p F φ E 0 hCA V hV hFr)

theorem O2S_of (hPSS : modulePresentationSurfaceCase p) : SurfaceSubgroupKillingPolynomial p := by
  intro F _ _ _ _ _ _ φ E m hCA V hV hS
  exact O2P_closed p F φ E m hCA V hV (hPSS F φ E m hCA V hV hS)

theorem traceBound_free_of_traceBound (hAP : traceBoundOfPresentation p) : FreeSubgroupTraceBound p := by
  intro F _ _ _ _ _ _ φ E m Q hCA hPin V hV hFr
  exact hAP F φ E m Q hCA hPin V hV (modulePresentationFreeCase_holds p F φ E m hCA V hV hFr)

theorem surfaceSubgroupTraceBound_of_presentation (hAP : traceBoundOfPresentation p) (hPSS : modulePresentationSurfaceCase p) : SurfaceSubgroupTraceBound p := by
  intro F _ _ _ _ _ _ φ E m Q hCA hPin V hV hS
  exact hAP F φ E m Q hCA hPin V hV (hPSS F φ E m hCA V hV hS)

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
