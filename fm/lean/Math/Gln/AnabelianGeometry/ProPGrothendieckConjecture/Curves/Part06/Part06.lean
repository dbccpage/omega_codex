import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Preliminaries
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part02.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part02.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part02.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.RadicialLayerNorms

namespace ProPGrothendieck.CurveTowers.X
open ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K
theorem j_ex : CurveTowers.X.E.CompleteConclusion :=
  have ui := CurveTowers.UI_of_UG2 HyperbolicCurves.isomorphismGeometricOverBase_and_examples.2.2
  CurveTowers.X.E.ex_of (CurveTowers.l1_of (CurveTowers.l0_of IR.normalSubgroupsSpanEqually_holds IR.b1_holds IR.t3_holds (CurveTowers.smoothCharacterLemma_of_smoothVectorsLemma CurveTowers.dn_holds (CurveTowers.smoothVectorsLemma_of IR.projectivePGroupCommutingPowers_holds)))) CurveTowers.X.E.l2_of (CurveTowers.layerAuxiliaryLemma_of_layerIndependenceLemma ui (CurveTowers.group_statement_of_layer_independence HyperbolicCurves.nonhyperellipticGenusSixCondition_holds HyperbolicCurves.t9_holds HyperbolicCurves.twistedCanonical_holds IR.normalSubgroupsSpanEqually_holds ui) CurveTowers.group_auxiliary_statement_holds) (CurveTowers.e2_of HyperbolicCurves.th_head.1) CurveTowers.e3_holds
theorem part06_lemma3 (gr : CurveTowers.X.CompleteLayerLemma) (d1 : CurveTowers.X.L.D1) (cd : CurveTowers.X.L.CompleteCoreLemma) : CompleteCurveLogFormOneZero :=
  have c1 := CurveTowers.W.x_c1 B.h0_of
  have ft := CurveTowers.W.form_statement_of_smooth_layers lu_holds₂
  CurveTowers.M.curve_statement_of_distinct_characters CurveTowers.X.E.enoughLayersLemma_holds j_ex (CurveTowers.V.hyperellipticOrbitLemma_of_layer_metabelian CurveTowers.V.hyperellipticLayerLemma_holds (CurveTowers.X.metabelianQuotients_of_complete_lemmas B.inertialCentralizerLemma_holds ft c1 (CurveTowers.W.generalDiscSecondLemma_of_lu lu_holds₂) CurveTowers.X.completeNormSupportLemma_holds gr (CurveTowers.X.auxiliary_reduction_of lu_holds₂) CurveTowers.X.exists_tame_map_holds (CurveTowers.V.x_e2 lu_holds₂ (CurveTowers.W.fn_of lu_holds₂)) (CurveTowers.X.circleAuxiliaryStatement_of₂ ft) (CurveTowers.W.passageToBoundary_of_generalDiscFirstLemma lu_holds₂ c1))
    (CurveTowers.W.circleConnectingLemma_of lu_holds₂ (CurveTowers.W.lt_of lu_holds₂) (B.layerCount_of' lu_holds₂ B.h0_of B.h1_of) (B.section02_lemma4 lu_holds₂) B.disc_reparametrization_holds B.inertialCentralizerLemma_holds B.c4_of CurveTowers.T.L.pt_holds CurveTowers.T.L.localDiscEquivariance_holds CurveTowers.T.L.di_holds₂ TM_holds₂ d1 cd)) CurveTowers.L.lc_holds
end ProPGrothendieck.CurveTowers.X
