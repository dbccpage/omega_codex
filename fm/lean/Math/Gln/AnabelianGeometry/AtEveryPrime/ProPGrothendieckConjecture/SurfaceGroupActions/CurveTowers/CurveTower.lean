import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.HyperbolicTowerSignature
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.HyperbolicTowerConverse

namespace ProPGrothendieck.TowerLevels₃

theorem curveTower_F0_atEveryPrime : TowerOfCurveHasGroupTypeAtEveryPrime := fun p _ P K Ω Q _ _ _ _ _ _ _ _ _ _ _ M C h hp hm hι hC hc hs hk T e hT =>
  ⟨fun _ H => ⟨towerHasGroupType_of_hyperbolic_curve_atEveryPrime hp hm hι H hT, H.2.2.2.2.2.trans (sb_eq_inertia_images hC hc hs hT).symm⟩, exists_marked_curve_of_towerHasGroupType_atEveryPrime p P K Ω Q M C h hp hm hι hC hc hs hk T e hT⟩

end ProPGrothendieck.TowerLevels₃
