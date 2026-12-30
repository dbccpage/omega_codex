import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GeometricAutomorphism.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GaloisExtension

namespace ProPGrothendieck.HyperbolicCurves
theorem towerFiniteImageAutomorphism_one (hsm : TowerCoveringProperty 1) : TowerFiniteImageAutomorphism 1 := fg_of auxiliaryStatement_holds₃ hsm
theorem towerFiniteImageAutomorphism_zero (gtp : GT') (hsm : ∀ n, TowerCoveringProperty n) : TowerFiniteImageAutomorphism 0 := fun p _ P K Ω _ _ _ _ _ L _ C a b c =>
  towerFiniteImageAutomorphism_one (hsm 1) p P K Ω L C a b (gtp p 0 K K c).1
end ProPGrothendieck.HyperbolicCurves
