import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part04.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part05.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part05.Part01

namespace ProPGrothendieck.CurveTowers.X
theorem cx_head : CompleteCurveLogFormOneZero ∧ CurveMembersProperty := ⟨part06_lemma3 (CurveTowers.X.gr_of CurveTowers.X.E.freeClassesOnHighLevels_holds) j_d1 curve_towers_aux_condition, CurveTowers.X.cm_of CurveTowers.X.P.ordinaryIndexIsPrimePower_holds (CurveTowers.X.P.discOfPole_of_padicSubfieldFreeCriterion CurveTowers.G.fr_head CurveTowers.V.hyperellipticLayerLemma_holds)⟩
end ProPGrothendieck.CurveTowers.X
