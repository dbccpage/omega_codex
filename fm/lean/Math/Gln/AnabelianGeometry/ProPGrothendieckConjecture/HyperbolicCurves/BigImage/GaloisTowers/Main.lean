import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerStatements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
theorem towerMapsGeometric_of_infiniteImage (_gtp : GT') (_hsm : ∀ n, TowerCoveringProperty n) (h : ∀ n, TowerInfiniteImageGeometric n ∧ TowerInfiniteImageOfTripod n) : TowerMapsGeometric := by
  intro n p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ C' A e _ _ _ _ φ j p2 pP gt hL fg tr fin c s k na cφ o u r H
  exact (h n).1 p P K Ω Ω' E L L' C' A e φ j p2 pP gt hL fg tr fin c s k na cφ o u r (H.elim id ((h n).2 p P K Ω' L' C' p2 pP gt fg tr fin na))
end ProPGrothendieck.HyperbolicCurves
