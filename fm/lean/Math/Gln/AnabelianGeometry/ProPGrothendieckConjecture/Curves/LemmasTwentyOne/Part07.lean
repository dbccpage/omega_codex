import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part33
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part12

namespace ProPGrothendieck.CurveTowers.U
open ProPGrothendieck.CurveTowers.T.K (lu_holds₂ rm_holds₂)
open M
theorem dr_holds : M.EllipticTowerStatement := M.ellipticTowerStatement_of T.B.h0_of ellipticAuxiliaryLemma_holds
theorem limitConsequence_ab : M.LimitCurveAuxiliaryStatement := ab_of A.P.rc_holds
theorem mb_of_w1_w2_w6_le_ml (w1 : W.W1) (w2 : W.W2) (w6 : W.W6) (le : M.LeadInFunctionFields) (ml : M.EllipticLeadLemma) : T.B.LeadingTermExists :=
  metabelianQuotients_of w1 limitConsequence_ab le (surfaceActionLimitTower_of limitConsequence_ab) (mc_of T.B.genusOneAuxiliaryLemma_holds lu_holds₂ rm_holds₂ limitConsequence_ab ellipticAuxiliaryLemma_holds (unramifiedRootsLemma_of ellipticAuxiliaryLemma_holds dr_holds ex_of)) (limit_statement_of_elliptic_tower T.B.genusOneAuxiliaryLemma_holds lu_holds₂ rm_holds₂ limitConsequence_ab ellipticAuxiliaryLemma_holds w2 w6 T.B.inertialCentralizerLemma_holds dr_holds) ml
end ProPGrothendieck.CurveTowers.U
