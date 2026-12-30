import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeCase.Membership
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FamiliesOfCurves.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.AutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Steps.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.ComplexBases
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Steps.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.VirtualUnipotence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Weights.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Weights.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Weights.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Weights.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.LogarithmMultiple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Steps.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Steps.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.ComplexMembers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.UnipotentCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.FixedField.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.GroupOfPairs

namespace ProPGrothendieck.SO.S
theorem no_all : S.NoCyclotomicWeightData :=
  have lf := fixedPoints_statements_hold.2
  have bw := (P.s1_and_bw_of_cg_fm_pl_nu_wl P.logarithmWeights_statements_hold).2 P.r3_holds (H.mainStatement_of_hypotheses fixedPoints_statements_hold.1 H.h1_holds H.h2_holds H.h3_holds H.h4_holds H.h5_holds)
  have wa := firstWeightCondition_of commutatorFlagStatement_holds bw
  have wc := weightsEqualOne_of commutatorFlagStatement_holds wa (weightsInZeroOneTwo_of commutatorFlagStatement_holds bw wa) (wp_of commutatorFlagStatement_holds) F.t4_holds
  have rt := U.rootsOfFiniteOrder_of VirtuallySolubleAction.sectionsFoxVectorsFibres_holds fixedPoints_soluble_action_statement
  have t1 := U.t1_of rt U.auxiliary_proposition_of U.t0_of
  have en := U.universalNorms_statement_of_degree_two U.dualsAreNorms_holds U.t0_of lf (U.r1_of U.dualsAreNorms_holds) V.q1_holds V.q2_holds V.auxiliary_proposition_holds₂ C.intersection_numbers_exist
  no_of commutatorFlagStatement_holds F.in_holds (F.nearIdentityNodeStatement_of_inertiaLogWeight VirtuallySolubleAction.truncatedGroupRingExists_holds VirtuallySolubleAction.cl_holds VirtuallySolubleAction.tangentOfKeepsLine_holds VirtuallySolubleAction.tangentIntegration_holds) (automorphismSetCondition_of commutatorFlagStatement_holds wc rt (F.t0_of (VirtuallySolubleAction.derivedLengthBounded_of_nodalCurveReduction VirtuallySolubleAction.nodalCurveReduction_holds₇)) F.tr_holds)
    (f1_of commutatorFlagStatement_holds lf F.in_holds wa wc (F.transfer_statement_of lf F.in_holds rt) (U.isotropicTowerHasNode_of U.dualsAreNorms_holds U.t0_of t1 en)) (U.universalNormDualClass_of (U.u2_of U.dualsAreNorms_holds U.t0_of t1) en)
theorem weightSubgroupAnyDimension_holds : S.WeightSubgroupAnyDimension :=
  have rc := IR.SingleIrreducibleLayer.rc_of IR.SingleIrreducibleLayer.fg_holds IR.SingleIrreducibleLayer.specializationOfConstantField_holds IR.SingleIrreducibleLayer.discHasNoDegreePCover_holds (IR.SingleIrreducibleLayer.sd_of MarkedExtensions₂.L.markedExtension_head.1)
  have hp := IR.SingleIrreducibleLayer.hp_of (IR.SingleIrreducibleLayer.ab_of (IR.SingleIrreducibleLayer.oneVariableCharacterStatement_of rc) IR.SingleIrreducibleLayer.freeFieldsLinearlyDisjoint_holds)
  weightSubgroupAnyDimension_of (g1_of (au_of_dt_of_exists_openSubgroup_sm IR.SingleIrreducibleLayer.largeEigenvaluesLargeMultiplier_holds fun _ _ _ Z => VirtuallySolubleAction.exists_open_trivial_on_frattini_mod_inner Z) IR.SingleIrreducibleLayer.exists_padicUnits_hom_ker_isOfFinOrder (invariantFormsVanish_of rc) (nn_of IR.SingleIrreducibleLayer.closureStatement_holds hp ht_holds G.senTheoryLemma_holds) (representationFamilyStatement_of IR.SingleIrreducibleLayer.closureStatement_holds hp ht_holds))
theorem lc_head : S.LC ∧ ComplexBaseExamples :=
  have h := lc_of y_fn VirtuallySolubleAction.mv_head.1 VirtuallySolubleAction.solubleNormalSubgroupFinite_holds mv_free.2 (IR.algClosedCase_of_subPadicSubfieldExists IR.sk_holds) weightSubgroupAnyDimension_holds no_all
  ⟨h, lcm_of h mv_free.2 cor_mem.2.2.2⟩
end ProPGrothendieck.SO.S
