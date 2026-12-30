import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GluingToPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.CentralCocycleGluing

namespace ProPGrothendieck.SO.M
theorem pairingOnDouble : PairingOnDouble₂ := cp_of_gluing_maps fun _ _ M l W _ o e => gl_holds M l W o e
theorem pairingOnDouble_holds : PairingOnDouble₂ := pairingOnDouble
end ProPGrothendieck.SO.M
