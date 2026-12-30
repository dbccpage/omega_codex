import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Preliminaries
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section15.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part54
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main

namespace ProPGrothendieck.CurveTowers.V
open ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K
theorem part06_lemma4 (e2 : E2) : TwoTowerLeadingTermExists :=
  have c1 := W.c1_of lu_holds₂ B.h0_of
  have ri := W.passageToBoundary_of lu_holds₂ B.h0_of c1
  have dm := W.rootsOnDisc_of lu_holds₂ B.h0_of
  metabelianQuotients_of_ramifiedLayersLemma G.fr_head B.inertialCentralizerLemma_holds c1 ri dm gr_holds (d0_of B.inertialCentralizerLemma_holds c1 ri dm) tameStatement_holds (auxiliary_reduction_of lu_holds₂) e2 (nonvanishingLeadingTermConstant_of G.fr_head)
theorem j_cw (e2 : E2) : HyperellipticOrdinaryTheorem := CurveTowers.M.two_tower_curve_statement and_retractionRigidBallConclusion_holds.1 G.fr_head (hyperellipticOrbitLemma_of G.fr_head CurveTowers.S.SP_holds₂ CurveTowers.F.gm_head.2.1 hyperellipticLayerLemma_holds (part06_lemma4 e2) twoTowerConnectingLemma_holds) CurveTowers.L.lc_holds CurveTowers.M.proTwoSectionsEllipticCurve_holds₃
end ProPGrothendieck.CurveTowers.V
