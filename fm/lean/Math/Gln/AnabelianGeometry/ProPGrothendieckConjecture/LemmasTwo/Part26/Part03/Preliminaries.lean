import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Combination
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part61
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part55
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part52
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part56
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part51
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part57
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Assembly.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.LocalAction.Main

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open ProPGrothendieck.CurveTowers
theorem lf_all (ci : TailsGiveRigidCharacters₂) (o : O0) : LF :=
  have ui := UI_of_UG2 ProPGrothendieck.HyperbolicCurves.isomorphismGeometricOverBase_and_examples.2.2
  have sv := smoothVectorsLemma_of IR.projectivePGroupCommutingPowers_holds
  lf_of (l1_of (l0_of IR.normalSubgroupsSpanEqually_holds IR.b1_holds IR.t3_holds (smoothCharacterLemma_of_smoothVectorsLemma dn_holds sv))) X.E.l2_of (layerAuxiliaryLemma_of_layerIndependenceLemma ui (group_statement_of_layer_independence ProPGrothendieck.HyperbolicCurves.nonhyperellipticGenusSixCondition_holds ProPGrothendieck.HyperbolicCurves.t9_holds ProPGrothendieck.HyperbolicCurves.twistedCanonical_holds IR.normalSubgroupsSpanEqually_holds ui) group_auxiliary_statement_holds) (e2_of ProPGrothendieck.HyperbolicCurves.th_head.1) t1e_sq_holds
    (layerFromLayer_of (smoothVectorsAlongTorus_of_previous sv) (analyticQuotientKernelDetects_of IR.normalSubgroupsSpanEqually_holds IR.b1_holds IR.t3_holds) proPQuotientCocyclesPass_holds) proPQuotientCocyclesPass_holds enoughRamifiedLayers_restated ci o
theorem c1_pre (ci : TailsGiveRigidCharacters₂) (o : O0) : C1 ∧ C0 :=
  ⟨c1_of combinedAuxiliaryStatement_holds (t1e_t0 t1e_sq_holds proPQuotientCocyclesPass_holds enoughRamifiedLayers_restated ci ramifiedLayerConclusion_holds o) t1e_sq_holds (primeToPLayers_of CurvesPositiveChar.unramifiedLift_holds CurvesPositiveChar.u0_holds (lf_all ci o)) (modelProfiniteGroup_of_tameGenerator ProPGrothendieck.HyperbolicCurves.th_head.1 t1e_sq_holds) (openPartToGaloisGroup_of_tameGenerator ProPGrothendieck.HyperbolicCurves.th_head.1 t1e_sq_holds) fg_holds (is_of ProPGrothendieck.hv_holds) lm_holds gm_holds, c0_of curveGroupIsMotivic_holds⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
