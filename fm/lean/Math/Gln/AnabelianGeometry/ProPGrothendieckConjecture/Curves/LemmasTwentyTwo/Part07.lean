import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section12.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part24

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K ProPGrothendieck.CurveTowers.T.L
theorem two_tower_local_statement_holds : V.L.HyperellipticCoreLemma :=
  have f {P : Prop} (h : AllLocalLayersSmooth → T.L.LocalKummerFormExists → LocalDiscPointsLemma → LocalSheetsOfOneRadius → T.L.LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance → T.L.C2 → C3 → P) := h allLocalLayersSmooth_holds localKummerFormExists_holds pt_holds discConsequence_sh mx_holds₂ localKummerRootsExist_holds localDiscEquivariance_holds layerConsequence_c2 layerCorollary_c3
  V.L.hyperellipticCoreLemma_of localDiscEquivariance_holds layerCorollary_c3 (V.L.cl_of CurveTowers.R.r1_holds layerConsequence_r2 T.R.nonPowerTermRamifies_holds T.R.curveStatement_holds) (V.L.c2_of CurveTowers.R.r1_holds layerConsequence_r2 CurveTowers.R.loneTermRamifies_holds) (f virtuallySolubleAction_of) (V.L.hyperellipticLevelParameterLemma_of pt_holds layerCorollary_c3) (V.L.d5_of allLocalLayersSmooth_holds localKummerFormExists_holds pt_holds mx_holds₂ localKummerRootsExist_holds layerConsequence_c2 layerCorollary_c3 layerConsequence_d2)
    (f d6_of) (f c7_of) (V.L.d8_of allLocalLayersSmooth_holds localKummerFormExists_holds pt_holds layerConsequence_c2 layerCorollary_c3) (f characterReadAtRoot_of₂) (f localSheetsToOrbit_of)
theorem twoTowerConnectingLemma_holds : V.TwoTowerConnectingLemma := W.twoTowerConnectingLemma_of lu_holds₂ (W.lt_of lu_holds₂) (B.layerCount_of' lu_holds₂ B.h0_of B.h1_of) (B.section02_lemma4 lu_holds₂) B.disc_reparametrization_holds B.inertialCentralizerLemma_holds B.c4_of pt_holds localDiscEquivariance_holds di_holds₂ TM_holds₂ (V.L.d1_of localKummerFormExists_holds localKummerRootsExist_holds layerConsequence_c2) two_tower_local_statement_holds
end ProPGrothendieck.CurveTowers.V
