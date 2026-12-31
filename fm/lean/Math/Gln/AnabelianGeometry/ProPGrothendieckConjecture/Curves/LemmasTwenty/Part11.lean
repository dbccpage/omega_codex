import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part43
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section18.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section18.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section18.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section18.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part41

namespace ProPGrothendieck.CurveTowers.T
open L
theorem layerConsequence_c2 : L.C2 := c2_of allLocalLayersSmooth_holds localKummerFormExists_holds pt_holds discConsequence_sh mx_holds₂ localKummerRootsExist_holds localDiscEquivariance_holds
theorem layerConsequence_d2 : L.D2 := d2_of allLocalLayersSmooth_holds localKummerFormExists_holds pt_holds discConsequence_sh mx_holds₂ localKummerRootsExist_holds localDiscEquivariance_holds layerConsequence_c2
theorem layerConsequence_r2 : CurveTowers.R.R2 := by apply CurveTowers.R.r2_of <;> exact CurveTowers.R.r1_holds
theorem CD_of_C3_D5 (c3 : L.C3) (d5 : L.D5) : L.GenusOneCoreLemma :=
  have f {P : Prop} (h : AllLocalLayersSmooth → LocalKummerFormExists → LocalDiscPointsLemma → LocalSheetsOfOneRadius → LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance → L.C2 → C3 → P) := h allLocalLayersSmooth_holds localKummerFormExists_holds pt_holds discConsequence_sh mx_holds₂ localKummerRootsExist_holds localDiscEquivariance_holds layerConsequence_c2 c3
  f genusOneCoreLemma_of_local_lemmas (R.cl_of CurveTowers.R.r1_holds layerConsequence_r2 R.nonPowerTermRamifies_holds R.curveStatement_holds) (R.c2_of CurveTowers.R.r1_holds layerConsequence_r2 CurveTowers.R.loneTermRamifies_holds) (f virtuallySolubleAction_of) (f genusOneLevelParameterLemma_of) d5 (f d6_of) (f c7_of) (f d8_of layerConsequence_d2) (f characterReadAtRoot_of₂) (f localSheetsToOrbit_of)
theorem TM_holds₂ : L.TM := local_disc_statement_of_kummer_roots pt_holds discConsequence_sh mx_holds₂ localKummerRootsExist_holds localDiscEquivariance_holds
end ProPGrothendieck.CurveTowers.T
