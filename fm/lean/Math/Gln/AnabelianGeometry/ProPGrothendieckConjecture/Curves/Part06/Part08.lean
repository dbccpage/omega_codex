import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.SL
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part37
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part39
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part33
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part36
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part41
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part30
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section18.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section18.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section18.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section18.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part43
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part21

namespace ProPGrothendieck.CurveTowers.T
theorem gt_four (h0 : ProPGrothendieck.CurveTowers.T.B.GenusOneLayerStatement) (h1 : ProPGrothendieck.CurveTowers.T.L.C3) (h2 : ProPGrothendieck.CurveTowers.T.L.D5) (h3 : ProPGrothendieck.CurveTowers.T.B.LeadingTermExists) : T.GenusOneTheorem :=
  have a0 : ProPGrothendieck.CurveTowers.A.P.ClassesWithTwoPoles := ProPGrothendieck.CurveTowers.A.P.rc_holds
  have a1 : ProPGrothendieck.CurveTowers.T.K.SL := ProPGrothendieck.CurveTowers.T.K.sl_of 
  have a2 : ProPGrothendieck.CurveTowers.T.K.SmoothLayersFormModPower := ProPGrothendieck.CurveTowers.T.K.smoothLayersFormModPower_of_smooth_layer a1
  have a3 : ProPGrothendieck.CurveTowers.T.B.GenusOneLocalTowerLemma := ProPGrothendieck.CurveTowers.T.B.lt_of a2
  have a4 : ProPGrothendieck.CurveTowers.T.B.GenusOneLayerLemma := ProPGrothendieck.CurveTowers.T.B.genusOneLayerLemma_holds 
  have a5 : ProPGrothendieck.CurveTowers.T.B.C4 := ProPGrothendieck.CurveTowers.T.B.c4_of 
  have a6 : ProPGrothendieck.CurveTowers.T.B.TameMapLemma := ProPGrothendieck.CurveTowers.T.B.inertiaFixedTameClass_of a5
  have a7 : ProPGrothendieck.CurveTowers.T.B.GenusOneAuxiliaryLemma := ProPGrothendieck.CurveTowers.T.B.genusOneAuxiliaryLemma_holds 
  have a8 : ProPGrothendieck.CurveTowers.T.B.G9 := ProPGrothendieck.CurveTowers.T.B.g9_of a7
  have a9 : ProPGrothendieck.CurveTowers.T.B.K1 := ProPGrothendieck.CurveTowers.T.B.k1_of a7 a0
  have a10 : ProPGrothendieck.CurveTowers.T.B.H0' := ProPGrothendieck.CurveTowers.T.B.h0_of 
  have a11 : ProPGrothendieck.CurveTowers.T.B.H1 := ProPGrothendieck.CurveTowers.T.B.h1_of 
  have a12 : ProPGrothendieck.CurveTowers.T.B.DiscOverInertiaField := ProPGrothendieck.CurveTowers.T.B.layerCount_of' a2 a10 a11
  have a13 : ProPGrothendieck.CurveTowers.T.B.UniqueUpToLayer := ProPGrothendieck.CurveTowers.T.B.section02_lemma4 a2
  have a14 : ProPGrothendieck.CurveTowers.T.B.OtherParametersLemma := ProPGrothendieck.CurveTowers.T.B.disc_reparametrization_holds 
  have a15 : ProPGrothendieck.CurveTowers.T.B.InertialCentralizerLemma := ProPGrothendieck.CurveTowers.T.B.inertialCentralizerLemma_holds 
  have a16 : ProPGrothendieck.CurveTowers.T.L.LocalDiscPointsLemma := ProPGrothendieck.CurveTowers.T.L.pt_holds 
  have a17 : ProPGrothendieck.CurveTowers.T.L.LocalKummerRootsExist := ProPGrothendieck.CurveTowers.T.L.localKummerRootsExist_of 
  have a18 : ProPGrothendieck.CurveTowers.T.L.LocalDiscEquivariance := ProPGrothendieck.CurveTowers.T.L.eq_of a16 a17
  have a19 : ProPGrothendieck.CurveTowers.T.B.B1 := ProPGrothendieck.CurveTowers.T.B.b1_of a2 a3 a12 a13 a14 a15 a5 a16 a18
  have a20 : ProPGrothendieck.CurveTowers.T.L.LocalSheetsOfOneRadius := ProPGrothendieck.CurveTowers.T.L.sh_of a16
  have a21 : ProPGrothendieck.CurveTowers.T.L.LocalPoleRemovalLemma := ProPGrothendieck.CurveTowers.T.L.localPoleRemovalLemma_of a16 a20
  have a22 : ProPGrothendieck.CurveTowers.T.L.LocalZerosMoveWithClass := ProPGrothendieck.CurveTowers.T.L.localZerosMoveWithClass_of a16 a20 a21 a17
  have a23 : ProPGrothendieck.CurveTowers.T.L.N7 := ProPGrothendieck.CurveTowers.T.L.n7_of a16 a20 a21 a17 a18
  have a24 : ProPGrothendieck.CurveTowers.T.L.LocalDiscAuxiliaryLemma := ProPGrothendieck.CurveTowers.T.L.localDiscAuxiliaryLemma_of a16 a20 a21 a17 a18 a22 a23
  have a25 : ProPGrothendieck.CurveTowers.T.L.TM := ProPGrothendieck.CurveTowers.T.L.local_disc_statement_of_kummer_roots a16 a20 a21 a17 a18
  have a26 : ProPGrothendieck.CurveTowers.T.B.B3 := ProPGrothendieck.CurveTowers.T.B.b3_of a2 a3 a24 a25
  have a27 : ProPGrothendieck.CurveTowers.T.L.AllLocalLayersSmooth := ProPGrothendieck.CurveTowers.T.L.allLocalLayersSmooth_holds 
  have a28 : ProPGrothendieck.CurveTowers.T.L.LocalKummerFormExists := ProPGrothendieck.CurveTowers.T.L.localKummerFormExists_holds 
  have a29 : ProPGrothendieck.CurveTowers.T.L.C2 := ProPGrothendieck.CurveTowers.T.L.c2_of a27 a28 a16 a20 a21 a17 a18
  have a30 : ProPGrothendieck.CurveTowers.R.R1 := ProPGrothendieck.CurveTowers.R.r1_holds
  have a31 : ProPGrothendieck.CurveTowers.R.R2 := ProPGrothendieck.CurveTowers.R.r2_of ProPGrothendieck.CurveTowers.R.r1_holds
  have a32 : ProPGrothendieck.CurveTowers.T.R.NonPowerTermRamifies := ProPGrothendieck.CurveTowers.T.R.nonPowerTermRamifies_aux 
  have a33 : ProPGrothendieck.CurveTowers.T.R.NP := ProPGrothendieck.CurveTowers.T.R.curveStatement_holds 
  have a34 : ProPGrothendieck.CurveTowers.T.R.NonPowerAuxiliaryStatement := ProPGrothendieck.CurveTowers.T.R.cl_of a30 a31 a32 a33
  have a35 : ProPGrothendieck.CurveTowers.R.LoneTermRamifies := ProPGrothendieck.CurveTowers.R.loneTermRamifies_holds
  have a36 : ProPGrothendieck.CurveTowers.T.R.C2 := ProPGrothendieck.CurveTowers.T.R.c2_of a30 a31 a35
  have a37 : ProPGrothendieck.CurveTowers.T.L.LocalDiscAuxiliaryStatement := ProPGrothendieck.CurveTowers.T.L.virtuallySolubleAction_of a27 a28 a16 a20 a21 a17 a18 a29 h1
  have a38 : ProPGrothendieck.CurveTowers.T.L.GenusOneLevelParameterLemma := ProPGrothendieck.CurveTowers.T.L.genusOneLevelParameterLemma_of a27 a28 a16 a20 a21 a17 a18 a29 h1
  have a39 : ProPGrothendieck.CurveTowers.T.L.D6 := ProPGrothendieck.CurveTowers.T.L.d6_of a27 a28 a16 a20 a21 a17 a18 a29 h1
  have a40 : ProPGrothendieck.CurveTowers.T.L.C7 := ProPGrothendieck.CurveTowers.T.L.c7_of a27 a28 a16 a20 a21 a17 a18 a29 h1
  have a41 : ProPGrothendieck.CurveTowers.T.L.D2 := ProPGrothendieck.CurveTowers.T.L.d2_of a27 a28 a16 a20 a21 a17 a18 a29
  have a42 : ProPGrothendieck.CurveTowers.T.L.D8 := ProPGrothendieck.CurveTowers.T.L.d8_of a27 a28 a16 a20 a21 a17 a18 a29 h1 a41
  have a43 : ProPGrothendieck.CurveTowers.T.L.CharacterReadAtRoot₂ := ProPGrothendieck.CurveTowers.T.L.characterReadAtRoot_of₂ a27 a28 a16 a20 a21 a17 a18 a29 h1
  have a44 : ProPGrothendieck.CurveTowers.T.L.LocalSheetsToOrbit := ProPGrothendieck.CurveTowers.T.L.localSheetsToOrbit_of a27 a28 a16 a20 a21 a17 a18 a29 h1
  have a45 : ProPGrothendieck.CurveTowers.T.L.GenusOneCoreLemma := ProPGrothendieck.CurveTowers.T.L.genusOneCoreLemma_of_local_lemmas a27 a28 a16 a20 a21 a17 a18 a29 h1 a34 a36 a37 a38 h2 a39 a40 a42 a43 a44
  have a46 : ProPGrothendieck.CurveTowers.T.B.GenusOneConnectingLemma := ProPGrothendieck.CurveTowers.T.B.bridge_of_genusOne_layer_lemmas a2 a3 a4 a6 h0 a8 a9 a19 a26 a45
  have a47 : ProPGrothendieck.CurveTowers.T.GenusOneOrbitLemma := ProPGrothendieck.CurveTowers.T.B.genusOneOrbitLemma_of_metabelianQuotients a0 h3 a46
  part06_lemma2 a47
end ProPGrothendieck.CurveTowers.T
