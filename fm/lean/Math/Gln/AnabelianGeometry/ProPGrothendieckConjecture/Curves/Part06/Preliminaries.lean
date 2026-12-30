import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part04

namespace ProPGrothendieck.CurveTowers.L
theorem cc_of (ob : M.OneOrbitDistinctCharacters) : M.ClosedCurvesGoodOrdinary := by
  have ci := M.ci_of and_retractionRigidBallConclusion_holds.1 G.fr_head ob lc_holds
  intro p _ Y T v D x a b c d e K κ E _ _ _ _ _ _ _ _ _ _ N ι j π h1 h2 h3 h4 h5 h6 h7 h8 f
  exact ⟨M.proTwoSectionsEllipticCurve_holds₃ p Y T v D x a b c d e K κ E N ι j π h1 h2 h3 h4 h5 h6 h7 h8, ci p Y T v D x a b c d e K κ E N ι j π h1 h2 h3 h4 h5 h6 h7 h8 f⟩
end ProPGrothendieck.CurveTowers.L
