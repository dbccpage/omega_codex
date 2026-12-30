import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeCase.Membership
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.AutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Steps.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.StepAtPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.Degree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.CombinedWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.WeightLemma
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Roots.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Moments.ConstantMoments
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.BoundedCoefficients.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.BoundedCoefficients.IntegralForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Moments.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Unipotence.OpenNormalSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Layers.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Roots.OpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Roots.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Roots.FiniteOrderInner
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.FiniteIndexSubgroup.BaseCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.FiniteIndexSubgroup.Induction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Weights.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Weights.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Layers.PowersOnHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Layers.FixedField

namespace ProPGrothendieck.SO.A.U
theorem layerMatrixRepresentations_holds : LayerMatrixRepresentations := fun _ _ _ _ _ _ sw so _ _ o => (exists_flag_and_long_log_words_vanish sw so o).elim fun P h => h.2.2.2.elim fun r ju => G.unipotentLayer_a ⟨sw.2.1, fun e => (sw.2.2.2.2.2.1 e).1, s_gm sw⟩ o P h.2.1 r ju rfl
theorem unipotent_case_auxiliary : S.CompactAutomorphismMultiplier := S.au_of_dt_of_exists_openSubgroup_sm IR.SingleIrreducibleLayer.largeEigenvaluesLargeMultiplier_holds fun _ _ _ Z => VirtuallySolubleAction.exists_open_trivial_on_frattini_mod_inner Z
theorem constant_moments_or_inner_kernel : P.ConstantMomentsOrInnerKernel := H.mainStatement_of_hypotheses fixedPoints_statements_hold.1 H.h1_holds H.h2_holds H.h3_holds H.h4_holds H.h5_holds
theorem unipotent_roots_exist : SO.U.UnipotentRoots := SO.U.rootsOfFiniteOrder_of VirtuallySolubleAction.sectionsFoxVectorsFibres_holds fixedPoints_soluble_action_statement
theorem roots_are_homomorphisms : RootsAreHomomorphisms := auxiliary_statement_of_inputs (F.t0_of (VirtuallySolubleAction.derivedLengthBounded_of_nodalCurveReduction VirtuallySolubleAction.nodalCurveReduction_holds₇)) unipotent_roots_exist
theorem geometricGroupStatement_ne_zero : GeometricGroupStatement (· ≠ 0) :=
  have rc := IR.SingleIrreducibleLayer.rc_of IR.SingleIrreducibleLayer.fg_holds IR.SingleIrreducibleLayer.specializationOfConstantField_holds IR.SingleIrreducibleLayer.discHasNoDegreePCover_holds (IR.SingleIrreducibleLayer.sd_of MarkedExtensions₂.L.markedExtension_head.1)
  geometricGroupStatement_ne_zero_of_eq_one (g1_of unipotent_case_auxiliary IR.SingleIrreducibleLayer.exists_padicUnits_hom_ker_isOfFinOrder (quotientUnramifiedProP_of_measureValuedCocycles rc (measureValuedCocycles_of_hypotheses IR.SingleIrreducibleLayer.closureStatement_holds (IR.SingleIrreducibleLayer.hp_of (IR.SingleIrreducibleLayer.ab_of (IR.SingleIrreducibleLayer.oneVariableCharacterStatement_of rc) IR.SingleIrreducibleLayer.freeFieldsLinearlyDisjoint_holds)) S.ht_holds SO.G.senTheoryLemma_holds)))
theorem law_of (ro : RootsMapOntoRoots) (nd : CommonNodeExists) (rs : LongestWordsRestrictToLayer) (an : InnerLayerFiniteOrderMultiplier) (fs : StablePieceAtOne) (gd : DoubleWeightGoodPoint) (mg : GaugeMinorsStatement) (rw : RootWeightsAmongGenerators) (rg : BoundedCoefficientsAnyWords) : L0 ∧ L1 ∧ M0M ∧ GeometricOrbitComplexMembers :=
  have no := u_no P.logarithmWeights_statements_hold.1 P.logarithmWeights_ph_holds P.logarithmWeight_holds P.logarithmWeights_statements_hold.2.2.1 (P.noPlaneConstantMoments_of_jumpAlongLeaf (P.jumpAlongLeaf_of_twoLeafPointsFirstGood P.fc_holds₂ P.ba_holds₂ P.kw_holds₂ (P.l2_of VirtuallySolubleAction.nodalCurveReduction_holds₇)) P.kw_holds₂ (P.existsComplementedPoint_of_gradedBasesMoments VirtuallySolubleAction.nodalCurveReduction_holds₇ P.ba_holds₂)) P.r3_holds constant_moments_or_inner_kernel P.bilinearFormBlocks_holds P.logarithmWeights_statements_hold.2.2.2.1 roots_are_homomorphisms
    (innerOrConstantMoments_of_hypotheses fixedPoints_statements_hold.1 H.h2_holds H.h3_holds H.h4_holds H.h5_holds) an (oneRootConstantMoments_of_finite_rank exists_integral_shiftsPlane_unipotent (fp_of boundedDegreeOfFiniteRank_holds₂ (rationalLineWeightsAgree_of_weightLemma weightLemma_holds)) rg) (movingWeightPlane_of_gaugeMinors fs gd mg) rw longWordsVanishAndFlags_holds layerMatrixRepresentations_holds
    (rc_of ro nd rs unipotent_roots_exist fixedPoints_statements_hold.2 (inner_of_small_of_pow_mem_inner unipotent_case_auxiliary F.in_holds) (roots_auxiliary_of_preliminaries unipotent_case_auxiliary (F.nearIdentityNodeStatement_of_inertiaLogWeight VirtuallySolubleAction.truncatedGroupRingExists_holds VirtuallySolubleAction.cl_holds VirtuallySolubleAction.tangentOfKeepsLine_holds VirtuallySolubleAction.tangentIntegration_holds)))
  ⟨l0_of y_fn VirtuallySolubleAction.mv_head.1 VirtuallySolubleAction.solubleNormalSubgroupFinite_holds fixedPoints_statements_hold.1 IR.SingleIrreducibleLayer.closureStatement_holds geometricGroupStatement_ne_zero no mv_free.1, l1_of y_fn VirtuallySolubleAction.mv_head.1 VirtuallySolubleAction.solubleNormalSubgroupFinite_holds geometricGroupStatement_ne_zero no mv_free.2, cor_mem.2.2⟩
end ProPGrothendieck.SO.A.U
