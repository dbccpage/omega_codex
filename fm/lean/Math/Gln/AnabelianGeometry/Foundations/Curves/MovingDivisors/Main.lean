import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.SimplePole
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointRestriction.Main
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem movingDivisors_holds (h1 : M1) (h2 : M2) (h3 : M3) (h6 : M6) (hc : ModelConstantsStatement) : M8 :=
  movingDivisors_of_goodPairMovingLemma (gaussPointRestriction_holds h1 h2 h3) (goodPairMovingLemma_of_simplePole h2 h3 hc (existsSimplePoleOverGoodPlace_holds h1 h2 h3 h6 hc))

end PadicSections.G.LocalCurveModels
