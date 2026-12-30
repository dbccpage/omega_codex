import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part12.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part12.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part12.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part12.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part12.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part12.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part12.Lemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part12.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part12.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part03.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part03.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part12

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.L
open ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.L
theorem proP_auxiliary_theorem_holds : OfL := fun ls ku pt sh mx ky eq c2 c3 => ⟨t1_d1 ku ky c2, tailAuxiliaryStatement_of_powerSeriesLayers pt c3, t1_d8 ls ku pt c2 c3, t1_d5 ls ku pt sh mx ky eq c2 c3, normalisingMapsMoveZeros_of_powerSeriesLayers pt, sheetsToSingleOrbit_of eq c3, tower_zero_statement_of_powerSeriesLayers pt sh mx ky, circleAuxiliaryStatement_of ls ku pt sh mx ky eq c2 c3, circleCoreStatement_of_sheetsToSingleOrbit c3⟩
theorem all_holds : T1.L.D1 ∧ T1.L.NormalisingMapsMoveZeros ∧ T1.L.TM ∧ T1.L.CircleAuxiliaryStatement ∧ T1.L.CircleCoreStatement :=
  have f {P : Prop} (h : AllLocalLayersSmooth → CurveTowers.T.L.LocalKummerFormExists → LocalDiscPointsLemma → LocalSheetsOfOneRadius → CurveTowers.T.L.LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance → CurveTowers.T.L.C2 → C3 → P) := h allLocalLayersSmooth_holds localKummerFormExists_holds pt_holds discConsequence_sh mx_holds₂ localKummerRootsExist_holds localDiscEquivariance_holds layerConsequence_c2 layerCorollary_c3
  let ⟨d1, uq, d8, d5, en, eg, tm, di, cd⟩ := f proP_auxiliary_theorem_holds
  ⟨d1, en, tm, di hz_holds₂ discConsequence_n7, cd (CurveTowers.X.L.cl_of CurveTowers.R.r1_holds layerConsequence_r2 CurveTowers.T.R.nonPowerTermRamifies_holds CurveTowers.T.R.curveStatement_holds) (CurveTowers.X.L.c2_of CurveTowers.R.r1_holds layerConsequence_r2 CurveTowers.R.loneTermRamifies_holds) (f virtuallySolubleAction_of) uq (d5 layerConsequence_d2) (f d6_of) (f c7_of) d8 (f characterReadAtRoot_of₂) (eg en)⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.L
