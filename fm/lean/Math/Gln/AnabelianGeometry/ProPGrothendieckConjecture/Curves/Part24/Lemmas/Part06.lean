import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part03.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part03.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part03.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part03.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part03.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part03.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.L
theorem j_d1 : CurveTowers.X.L.D1 := CurveTowers.X.L.d1_of localKummerFormExists_holds localKummerRootsExist_holds layerConsequence_c2
theorem curve_towers_aux_condition : CurveTowers.X.L.CompleteCoreLemma :=
  have f {P : Prop} (h : AllLocalLayersSmooth → CurveTowers.T.L.LocalKummerFormExists → LocalDiscPointsLemma → LocalSheetsOfOneRadius → CurveTowers.T.L.LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance → CurveTowers.T.L.C2 → C3 → P) := h allLocalLayersSmooth_holds localKummerFormExists_holds pt_holds discConsequence_sh mx_holds₂ localKummerRootsExist_holds localDiscEquivariance_holds layerConsequence_c2 layerCorollary_c3
  CurveTowers.X.L.completeCoreLemma_of_lemmas localDiscEquivariance_holds layerCorollary_c3 (CurveTowers.X.L.cl_of CurveTowers.R.r1_holds layerConsequence_r2 CurveTowers.T.R.nonPowerTermRamifies_holds CurveTowers.T.R.curveStatement_holds) (CurveTowers.X.L.c2_of CurveTowers.R.r1_holds layerConsequence_r2 CurveTowers.R.loneTermRamifies_holds) (f virtuallySolubleAction_of) (CurveTowers.X.L.completeLevelParameterLemma_of_powerSeriesLayers pt_holds layerCorollary_c3)
    (CurveTowers.X.L.d5_of allLocalLayersSmooth_holds localKummerFormExists_holds pt_holds mx_holds₂ localKummerRootsExist_holds layerConsequence_c2 layerCorollary_c3 layerConsequence_d2) (f d6_of) (f c7_of) (CurveTowers.X.L.d8_of allLocalLayersSmooth_holds localKummerFormExists_holds pt_holds layerConsequence_c2 layerCorollary_c3) (f characterReadAtRoot_of₂) (f localSheetsToOrbit_of)
end ProPGrothendieck.CurveTowers.X
