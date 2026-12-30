import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.FieldClass

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
theorem nf_of (_gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (ib : ProPGrothendieck.HyperbolicCurves.InfiniteImageOfUnitEquation) (np : ProPGrothendieck.HyperbolicCurves.NP) : ProPGrothendieck.HyperbolicCurves.FullGroupMapsGeometric := by
  intro p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ C' A e _ _ _ _ φ j hp pP g hL fg tr fin cj sj kj na cφ op ur ga hP t m
  exact np p P K Ω Ω' E L L' C' A e φ j hp pP g hL fg tr fin cj sj kj na cφ op ur ga (t.imp fun _ h => h.1) (ib p P K Ω' L' C' hp pP g fg tr fin na hP t m)
end ProPGrothendieck.HyperbolicCurves
