import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.LinearMapsModInner

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
theorem geometricAutomorphismReduction_of_parts (gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) (x0 : X0) (x1 : X1) (x2 : X2) : XPg := fun p _ K Ω _ _ _ _ _ L C a b c d h =>
  have z := x0 p K Ω L C a b c d
  x2 _ _ z.1 z.2.1 z.2.2 (x1 p K Ω L C a b c d h)
end ProPGrothendieck.HyperbolicCurves
