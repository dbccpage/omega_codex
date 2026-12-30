import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part07.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part07.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.HomTheorem.Statement

namespace ProPGrothendieck.CurveTowers.A
theorem e2_holds : E2 :=
  have sm := ballToAllCharacters_of_groupTupleLemma groupTupleLemma_holds
  e2_of (oneLevelConclusion_of_lemma (lf_of (in_of groupTupleLemma_holds sm cuspFillingLemma_holds homologyModPRigidity_holds layerGivesCurveMap_holds (h1_of groupTupleLemma_holds sm l0_holds cuspFillingLemma_holds)) groupTupleAuxiliaryLemma_holds (groupTupleSecondLemma_of_lemma g2_holds) layerAuxStatement_holds))
    (filledCuspLemma_of_lemmas (q1_of fieldMapsAct_holds) (q2_of HyperbolicCurves.th_head.1 cuspFillingLemma_holds homologyModPRigidity_holds fieldMapsAct_holds w0_of)) d3_of
theorem part06_lemma5 (ob : OrdinaryOrbitLemma) : OrdinaryGenusOneTheorem := ordinaryGenusOneTheorem_of_orbitLemma e2_holds ob (ci_of L.lc_holds) proTwoSectionsEllipticCurve_holds₂
end ProPGrothendieck.CurveTowers.A
