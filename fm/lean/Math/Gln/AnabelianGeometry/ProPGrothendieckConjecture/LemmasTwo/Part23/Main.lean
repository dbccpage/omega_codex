import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part21.Main.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PuncturedLineGroups.Generators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.InnerGroupReducible
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.DeepSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.AdditiveMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part30
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part34
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part35
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part10

namespace ProPGrothendieck.VirtuallySolubleAction
theorem tf_all : MotivicMarkedExtensions.IrreducibleMotivesCurve.IrreducibleLayersOfThisForm ∧ BoundedFunctionRingProperties :=
  have hKR : BoundedRingNoetherianFactorial := boundedRingNoetherianFactorial_holds
  have hMK : FiniteOrderZerosOnWalls := mk_holds
  have hBF : BoundedFunctionRingProperties := boundedFunctionRingProperties_of_noetherianFactorial hKR hMK
  have hRM : NormalSubgroupsSpanOnConstituents := auxMarkingOrReciprocity_holds
  have hKE : DeepGroupProperties := deepGroupProperties_holds
  have hUN : SpansStabiliseUniformly := spansStabiliseUniformly_of_deepGroupProperties hBF hRM hKE
  have hTR : CommutatorsUnipotentOfSubtorus := tr_of hBF hRM
  have hLG : LogarithmsOnPolynomialFunctions := nodalCurveReduction_holds₇
  have hS2 : S2 := s2_holds
  have hSL : SL := sl_holds
  have hII : IndexIsInteger := indexIsInteger_of_nodalCurveReduction hLG hS2
  have hKU : LeafTranslationRingHom := leafTranslationRingHom_holds
  have hLA : LA := logarithm_extension_holds
  have hWR : RanksBoundedByWeights := ranksBoundedByWeights_holds
  have hLF : LF := leafWeights_of_leafTranslationRingHom hLG hS2 hKU hLA hMK hWR
  have hOD : IndexHasOrderFour := indexHasOrderFour_of_nodalCurveReduction hLG
  have hAD : IndexCyclicCoveringRelation := ad_of hLG hS2
  have hFS : StableFlatsSuffice := fs_holds
  have hJN : GeneralPointsJoinedByTranslations := generalPointsJoinedByTranslations_holds
  have hIV : IndexInvariance := indexInvariance_of_nodalCurveReduction hLG hSL
  have hFL : FlatDecomposition := flatDecomposition_holds
  have hUQ : TransformUniqueRankLeOrder := transformUniqueRankLeOrder_holds
  have hFK : CyclicCoveringFixedClasses := cyclicCoveringFixedClasses_holds
  have hDS : DescentAlongLayers := classUpToUnit_holds
  have hTW : NonconstantFiniteOrderAdditive := tw_of hFL hUQ hFK hDS
  have hM2 : M2 := m2_of hLG hS2 hSL hII hLF hOD hAD hFS hJN hIV hTW
  have hH2 : H2 := h2_of hBF hUN hTR hM2
  have hHF : RankEqHilbertFunctionDifference := hf_holds
  have hIE : RanksWithAlgebraicConstants := ranksWithAlgebraicConstants_of_hilbertFunction hBF hHF
  have hPE : RisingFamiliesPersist := risingFamiliesPersist_of_ranks hBF hIE
  have hSW : SplittingSymmetries := splittingSymmetries_holds
  have hKP : PrimitivesFromValuesAndPairing := primitivesFromValuesAndPairing_holds
  have hYK' : YK' := stableFamilies_of_noetherianFactorial hKR hKP hKE
  have hUL : CommonConstituentsAreRare := commonConstituentsAreRare_of_boundedFunctionRing hBF hUN
  have hP1 : P1 := p1_of hBF hUN hUL hPE
  have hKW : StepsDeterminedByTraces := stepsDeterminedByTraces_holds
  have hTS : TensorAtIndependentPointsSimple := auxiliary_proposition_holds
  have hDX : GenericPointDerivations₂ := genericPointDerivations_holds
  have hRY : ProductStepKilledAlongDirection := productStepKilledAlongDirection_of hDX hKW
  have hRU' : RU' := compositionFactors_of_stepsDeterminedByTraces hKW hTS hRY
  have hP2 : P2 := p2_main hBF hYK' hPE hRU'
  have hKT : TracesOfConstantDeformations := tracesOfConstantDeformations_of_nodalCurveReduction hBF hUN hLG
  have hLE : IndexInvariantUnderTwist := le_of hLG hS2 hKU hLA
  have hA0 : A0 := a0_of hLG hS2 hSL hII hLF hLE
  have hJZ : DerivedLengthBounded := derivedLengthBounded_of_nodalCurveReduction hLG
  have hKA : MovingPartHasNonzeroTrace := movingPartHasNonzeroTrace_of_hypotheses hBF hUN hUL hTR hA0 hJZ
  have hKS : SaturatedFamilies₂ := saturatedFamilies_of_boundedRingNoetherianFactorial hKR hKP
  have hc0S : c0S := c0s_holds
  have hC0 : C0 := c0_core hUN hKS hc0S
  have hT0 : T0 := t0_of hBF hUN hC0 hIE
  have hH3 : H3 := h3_of hBF hUN hPE hSW hYK' hUL hP1 hP2 hKT hKA hLG hJZ hC0 hT0
  have hKCR : ConstituentPartsRise := constituentPartsRise_holds
  have hH4 : H4 := h4_holds
  have hHB : NoIsotropicMovingPart := noIsotropicMovingPart_of_hypotheses_aux hKP hKS hBF hUN hPE hSW hYK' hUL hP1 hP2 hKT hKA
  have hH4' : H4' := h4p_of hKCR hPE hC0 hT0 hH4 hHB
  have hYI : StableFamilyInclusion := yi_of_ru hRU'
  have hOC : TranslateCount := oc_of_bf_fk_ds hBF hFK hDS
  have hNI : NoIdempotentAtTrivialCharacter := ni_of_ks hKS
  have hKZ : SectionsFoxVectorsFibres := sectionsFoxVectorsFibres_holds
  have hCX : SplittingsReadOnFiniteRegularForms := uniqueSolutionRegular_of_deepGroupProperties hKR hKZ hKP hKE
  have hFT : FT := uniquenessCriterion_of_stepsDeterminedByTraces hKW hTS hRY hPE
  have hJA : JumpDivisorsFiniteContainPolar := jumpDivisorsFiniteContainPolar_of_splittingSymmetries ⟨hBF, hUN, hUL, hPE, hSW, hYK', hYI⟩ hCX hFT hP1
  have hJS : JumpDivisorsLayerProperty := jumpDivisorsLayerProperty_of_splittingSymmetries ⟨hBF, hUN, hUL, hPE, hSW, hYK', hYI⟩ hCX hFT hP1
  have hJL : PolarDivisorsLayerProperty := jl_of_pe hPE
  have hDV : StableDivisorDichotomy := stableDivisorDichotomy_of_finiteOrderZerosOnWalls hMK
  have hJT : ProjectorPolarDivisorsCondition := divisorTraces_of_jumpDivisorsFiniteContainPolar ⟨hBF, hUN, hUL, hPE, hSW, hYK', hYI⟩ hLG hJZ hDV hP1 hP2 hKT hJA
  have hHO : NoOrthogonalSplitting := ho_of ⟨hBF, hUN, hUL, hPE, hSW, hYK', hYI⟩ hOC hNI hJA hJS hJL hJT
  have hIL : SplittingsLinearSymmetric := splittingsLinearSymmetric_of_uniqueness hCX hFT
  have hTV : TrivialStepCharacterConstant := trivialStepCharacterConstant_holds
  have hKF : LayersAndProductsFreeHomology := kf_holds
  have hI1 : I1 := i1_of hBF hKF hKS hYI hIL
  have hSA : SplittingFromCoveringToBlocks := sa_holds
  have hI2 : I2 := i2_min hBF hYI hCX hFT hIL hSA
  have hI4 : I4 := i4_of hI2
  have hGT : TorsionBasesOffWalls := gt_of
  have hDO : NoCommonConstituentGeneralPairs := complete_curve_orbits_holds
  have hCY : BoundedStepsSpanAndReadSplittings := separatingElement_of_noCommonConstituent ⟨hBF, hUN, hUL, hPE, hSW, hYK', hYI⟩ hFT hDO
  have hPA : PathsCompose := PA_of_BF_of_CY hBF hCY
  have hPS' : PS' := psp_main hBF hYI hCY
  have hTB : LoopsPreserveNoProperSubspace := TB_of_BF_of_PA_of_PS hBF hPA hPS'
  have hG7 : G7 := cocyclePathSteps_of_torsionBases hBF hGT hDO hCY hTB
  have hGS : SimpleOfSimpleForPthPowerGrading := auxiliaryStatement_holds₃
  have hX8 : X8 := x8_of hGS
  have hJ8 : J8 := j8_of
  ⟨irreducibleLayersOfThisForm_of_lemmas hH2 hH3 hH4' hHO (h6_new MotivicMarkedExtensions.IrreducibleMotivesCurve.layersCofinal_holds hPE hYI hIL hTV hI1 (i3_new hI1 hI4) hHB hHO) hG7 (g8_new hUN hX8 hJ8), hBF⟩
end ProPGrothendieck.VirtuallySolubleAction
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
theorem tz_all : IrreducibleMotivesCurve.FirstMarkedMotiveStatement ∧ IrreducibleMotivesCurve.ActionNotSoluble :=
  have cl := cl_of cl_w_holds
  have dp := dp_of (marked_group_row_of_levels markedGroup_levels) marked_level_lemma_one_holds
  have ui := CurveTowers.UI_of_UG2 HyperbolicCurves.isomorphismGeometricOverBase_and_examples.2.2
  ⟨IrreducibleMotivesCurve.firstMarkedMotiveStatement_of_lemmas (fun p _ h => (CurvesOverTowers.kummerExponentsExist_holds p h 2).1) CurvesOverTowers.vertexValues_holds finitelyManyGraphClasses_holds xz_holds graphAuxiliaryStatement_holds cl (mainStatement_of_hypotheses CurvesOverTowers.smallGroupProperties_holds CurvesOverTowers.smallTowerSecondLemma_holds) valuesExistUnitValueOnto_holds valuesVaryContinuously_holds tw_holds (IrreducibleMotivesCurve.startsAndBallsOnLayers_of_hypotheses CurvesOverTowers.levelsRanksParameters_holds CurvesOverTowers.ev_holds CurvesOverTowers.localExpansionLemma_holds cl (IrreducibleMotivesCurve.s2_of CurvesOverTowers.levelsRanksParameters_holds CurvesOverTowers.ev_holds CurvesOverTowers.localExpansionLemma_holds CurvesOverTowers.K.inertiaNontrivialAtCusp_holds finitelyManyGraphClasses_holds cl
    (genusBasicProperties_of_hypotheses CurvesOverTowers.levelsRanksParameters_holds CurvesOverTowers.ev_holds CurvesOverTowers.K.inertiaNontrivialAtCusp_holds CurveAtEachPlace.curvesOfLayer_holds finitelyManyGraphClasses_holds xz_holds cl dp (CurvesOverTowers.V.zerosAreSplit_of_lemmas CurvesOverTowers.lm_of CurvesOverTowers.zeroSplits_aux (CurvesOverTowers.V.auxiliary_statement_of_smallGroupProperties SurfaceGroupCocycleLayers.auxiliary_group_statement_of CurvesOverTowers.smallGroupProperties_holds CurvesOverTowers.V.cyclotomicUnitRoot_holds)) n0_holds)
    (IrreducibleMotivesCurve.valuesMoveOnDeeperLevels_of_inertiaLiftsToGaussRing (CurvesOverTowers.V.zeroValuesInfiniteOrbits_of_smallGroupProperties SurfaceGroupCocycleLayers.auxiliary_group_statement_of CurvesOverTowers.smallGroupProperties_holds CurvesOverTowers.smallTowerSecondLemma_holds CurvesOverTowers.V.cyclotomicUnitRoot_holds) nz_holds zero_values_not_affine_of_residues))),
  IrreducibleMotivesCurve.actionNotSoluble_of_completeCurveLocalGroup CurveAtEachPlace.curvesOfLayer_holds dp cl xz_holds (fun _ _ _ _ _ => CurvesOverTowers.K.Kp_le_J_implicit) (IrreducibleMotivesCurve.completeCurveLocalGroup_of_characteristic_subgroups (CurveTowers.layerAuxiliaryLemma_of_layerIndependenceLemma ui (CurveTowers.group_statement_of_layer_independence HyperbolicCurves.nonhyperellipticGenusSixCondition_holds HyperbolicCurves.t9_holds HyperbolicCurves.twistedCanonical_holds IR.normalSubgroupsSpanEqually_holds ui) CurveTowers.group_auxiliary_statement_holds) IrreducibleMotivesCurve.exists_characteristic_subgroup_five_le_index) (IrreducibleMotivesCurve.irreducibleImpliesNotSoluble_of_lemmas VirtuallySolubleAction.solubleNormalSubgroupFinite_holds (IR.inner_group_not_irreducible_on_layer IR.foxVectorStatement_holds) IrreducibleMotivesCurve.trivial_on_frattini_quotient_near_id)⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
theorem z_ne : IrreducibleMotivesCurve.SecondReductionStatement₃ :=
  have jm := IR.foxMatrixStatement_of_foxVector IR.foxVectorStatement_holds
  IrreducibleMotivesCurve.ne_of IR.universalStatement_holds SO.y_fn CurveAtEachPlace.V.tz_all.2 (irreducibleLayerConsequence_of_lemmas trivial_on_frattini_quotient_near_id SO.y_fn VirtuallySolubleAction.tf_all.1) (irreducibleOffFinitelyManyWalls_of_hypotheses IR.universalStatement_holds IR.foxVectorStatement_holds jm IR.seriesVanishingAtTorsionPoints_holds (IR.surfaceFoxMatrixProducts_of IR.foxVectorStatement_holds) (IR.gi_of IR.foxVectorStatement_holds jm IR.seriesVanishingAtTorsionPoints_holds) VirtuallySolubleAction.tf_all.2) CurveAtEachPlace.V.tz_all.1
    (secondMarkedMotiveStatement_of_lemmas CurveAtEachPlace.S.edgeGroup_holds CurveAtEachPlace.S.j0_holds (CurveAtEachPlace.S.j1_of CurveAtEachPlace.S.exists_covering_of_character_ker CurveAtEachPlace.auxiliary_tower_statement_holds) CurveAtEachPlace.S.j2_holds CurveAtEachPlace.S.j3_holds (j5_of (fun _ _ _ _ _ => CurvesOverTowers.op_gal) (locallyConstant_character_eq_of_padic_hom_eq IR.universalStatement_holds) CurveAtEachPlace.S.cutOutDescentToPadics_holds) ProPGrothendieckLemmas.L.l7_all ProPGrothendieckLemmas.L.l8_all)
    CurveAtEachPlace.deep_layers_rank_no_loop (CurveAtEachPlace.k4_of CurveAtEachPlace.mv_holds CurveAtEachPlace.measureValuedCocycles_holds (CurveAtEachPlace.open_subgroup_preserves_two_families CurveAtEachPlace.mv_holds (CurveAtEachPlace.k2_of CurveAtEachPlace.mv_holds CurveAtEachPlace.k1_holds)))
theorem part23_lemma1 : IrreducibleMotivesCurve.ThirdMarkedMotiveStatement := proTwoSectionsEllipticCurve_of_senTheoryCharts (lv_of_ab (deepLevelsNoFiniteOrbit_of_hypotheses SO.M.existsDeepLevels_holds (SO.M.b0_of SO.M.existsDeepLevels_holds SO.M.treeOfFamily_holds SO.M.edgeGroupNotDeep_holds (SO.M.levelProjectionFormula_of_hypothesis SO.M.levelQuotients_step_holds) (SO.M.orthogonalLinesFiniteClasses_of_existsDeepLevels SO.M.existsDeepLevels_holds SO.M.pairingOnDouble_holds)) (SO.N.finiteOrbits_s1_holds (SO.N.exists_pow_small_automorphism SO.A.affine_first_preliminary) SO.FiniteOrbits₃.z_s1) SO.M.levelQuotients_step_holds))
  AbsoluteGenusZero.puncturedLineGenerator_holds MotivicMarkedExtensions.sq_holds (MotivicMarkedExtensions.localDataTransfer_of MotivicMarkedExtensions.sh_holds) MotivicMarkedExtensions.G.senTheoryCharts_holds₂ IrreducibleMotivesCurve.auxiliary_assertion_holds
theorem nm_head : IrreducibleMotivesCurve.IrreducibleMotivesGiveCurve ∧ IrreducibleMotivesCurve.CurvesAreMembers ∧ IrreducibleMotivesCurve.N1 ∧ CurveAtEachPlace.Z.ClosedMarkedCurvesMembers :=
  have nm := IrreducibleMotivesCurve.irreducibleMotivesGiveCurve_of_proTwoSections CurveAtEachPlace.curveOrPreservedClass_holds part23_lemma1 MotivicMarkedExtensions.W.g1_of CurveAtEachPlace.gc_holds z_ne
  have nc := IrreducibleMotivesCurve.irreducibleMotives_curvesAreMembers_of_atEachPlace MotivicMarkedExtensions.surfaceGroupThreePointCase_holds₂ proP_cover_lemma_holds
  ⟨nm, nc, IrreducibleMotivesCurve.n1_of nm nc MotivicMarkedExtensions.local_curve_over_fixed_field_holds AbsoluteGenusZero.z0_holds MotivicMarkedExtensions.G.local_curve_over_fixed_field_of CurveTowers.T.gt_holds, CurveAtEachPlace.Z.gm_holds⟩
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
