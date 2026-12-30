import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Steps.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.FiniteOrderUnitPairing

namespace ProPGrothendieck.SO.W
theorem unramifiedExtensions_step_of (ci : D.InfiniteIndexClosedSubgroups) (tr : D.ProductIsTransfer) (dy : D.DualOfFormAlongLevels) (mx : D.MaximalFiniteSubgroups) (au : S.CompactAutomorphismMultiplier) : PW := fun _ _ _ _ _ _ _ l c o e h n => inner_of_fixes_unit_pairing ci tr dy mx au c o e l h n
end ProPGrothendieck.SO.W
