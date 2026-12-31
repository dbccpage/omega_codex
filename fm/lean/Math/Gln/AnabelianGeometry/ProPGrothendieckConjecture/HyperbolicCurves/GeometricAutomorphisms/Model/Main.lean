import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.LinearMapsModInner

namespace ProPGrothendieck.HyperbolicCurves
theorem geometricAutomorphismModel_of_finiteExtension (_gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (_sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) (n0p : ProPGrothendieck.HyperbolicCurves.N0p) (xsg : ProPGrothendieck.HyperbolicCurves.XSg) : ProPGrothendieck.HyperbolicCurves.InnerElementsStatement := by
  intro p _ P k K Ω _ _ _ _ _ _ _ _ _ L _ C a b c d e f g
  exact xsg p P k K Ω L C a b c d e f g (.inr (.inr n0p))
end ProPGrothendieck.HyperbolicCurves
