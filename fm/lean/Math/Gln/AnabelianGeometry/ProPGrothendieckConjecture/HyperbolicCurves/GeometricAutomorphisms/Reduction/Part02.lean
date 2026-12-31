import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.LinearMapsModInner

namespace ProPGrothendieck.HyperbolicCurves
theorem outerActionKernelProperty_of_trivialCentraliser (_gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (_sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (n0p : ProPGrothendieck.HyperbolicCurves.N0p) (xpg : ProPGrothendieck.HyperbolicCurves.XPg) : ProPGrothendieck.HyperbolicCurves.OuterActionKernelProperty := by
  intro p _ K Ω _ _ _ _ _ L C a b c d
  exact xpg p K Ω L C a b c d (.inr (.inr n0p))
end ProPGrothendieck.HyperbolicCurves
