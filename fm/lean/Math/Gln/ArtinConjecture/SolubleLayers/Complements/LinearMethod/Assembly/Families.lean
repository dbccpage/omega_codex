import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.Families
import Gln.ArtinConjecture.SolubleLayers.Complements.Main.FamilyHypotheses
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace ArtinSoluble
attribute [local instance 2000] Main.trueLoci
theorem Main.Partner.F_proof : Main.FamilyTheorems := by
  have := _root_.AutomorphicCohomology.purN_proof
  have := _root_.AutomorphicCohomology.temperedPrincipalSeriesCochains_holds
  have := _root_.AutomorphicCohomology.cohIso_holds
  have := _root_.AutomorphicCohomology.zSplit_holds
  have := _root_.AutomorphicCohomology.twChar_holds
  have := _root_.AutomorphicCohomology.graysonHeightProperties_holds
  have := _root_.AutomorphicCohomology.calc_holds
  have := _root_.AutomorphicCohomology.smoothingProperties_holds
  have := _root_.TwistedTraceFormula.C.deg1
  have := _root_.TwistedTraceFormula.C.deg2
  have := _root_.AutomorphicCohomology.eigToDat_holds
  have := _root_.AutomorphicCohomology.dataComp_holds
  have := _root_.LocallySymmetricDeRham.eulerPoincareProperties_holds
  have := _root_.RegularReciprocity.LocalGlobal₂.locSan.1.2.2.1
  have h : ArtinGalois.Fam.F0_join ∧ ArtinGalois.Fam.UltrapowerFamilyRingProperties ∧ ArtinGalois.Fam.ScalarOperatorValueTheorem ∧ ArtinGalois.Fam.BlockPolynomialsStatement ∧ ArtinGalois.Fam.CentralCharacterStatement ∧ ArtinGalois.Fam.FamilyPolarisationStatement ∧ ArtinGalois.Fam.FamilyBaseChangeTheorem ∧ ArtinGalois.Fam.FamilyChangeOfDatum ∧ ArtinGalois.Fam.FamilyGermAtOrigin ∧ ArtinGalois.Fam.AxisWeightMapUnique ∧ ArtinGalois.Fam.FamilyAxisTheorem ∧ ArtinGalois.Fam.AxisGaloisImageOpen ∧ ArtinGalois.Fam.AxisOpenLocus ∧ ArtinGalois.Fam.AxisCharacterTheorem ∧ ArtinGalois.Fam.HidaFamilyLimitTheorem ∧ ArtinGalois.Fam.SliceBasicProperties ∧ ArtinGalois.Fam.SliceCompleteLocal ∧ ArtinGalois.Fam.SliceExistenceAndDensity ∧ ArtinGalois.Fam.CyclicGeneratorAction ∧ ArtinGalois.Fam.ComponentAnchorEtale ∧ ArtinGalois.Fam.FixedComponentCyclicDescent ∧ ArtinGalois.Fam.DescendedOldformExists ∧ ArtinGalois.Fam.SolubleDescentTheorem ∧ ArtinGalois.Fam.ToralCuspidalBaseChange ∧ ArtinGalois.Fam.FamilyThroughBasePointExists ∧ ArtinGalois.Fam.NonAbelianFiniteOrderPointTheorem ∧ ArtinGalois.Fam.SeedIsBaseChange ∧ ArtinGalois.Fam.FamilyComparisonProposition ∧ ArtinGalois.Fam.Up := by chain% [
    ArtinSoluble.L.Lat.twistedCohomologyEmbedding_holds, ArtinSoluble.X.Clozel.a2i, ArtinSoluble.X.Clozel.a2o, ArtinSoluble.X.Clozel.frN,
    ArtinSoluble.X.Clozel.inGt, ArtinSoluble.X.D9.LevDn_holds, ArtinSoluble.X.D9.LevUp_holds, ArtinSoluble.X.D9.N_InRat_holds,
    ArtinSoluble.X.D9.isotypicOfSameSpace_holds, ArtinSoluble.X.D9.inRat, ArtinSoluble.X.PrincipalBernsteinBlock.BernIdemW_holds, ArtinSoluble.X.F3.harmonicCochain_flath_isomorphism,
    ArtinSoluble.X.F3.harmonic_compactSupport_pairing, ArtinSoluble.X.Fr.CuspidalAlongTower.main, ArtinSoluble.X.Fr.FinModelHG_holds, ArtinSoluble.X.Fr.FinModelH_holds,
    ArtinSoluble.X.Fr.LevMatch_holds, ArtinSoluble.X.Fr.TowLev.smo, ArtinSoluble.X.d8.X2_holds, ArtinSoluble.X.d9.CenParC_holds,
    ArtinSoluble.X.d9.ideleNorm_holds, ArtinSoluble.X.d9.complexParameter_rank_one, ArtinGalois.BEnd.strongMultiplicityOne_holds, ArtinGalois.HarmonicCochainModel.classMapClausesForAll_holds,
    ArtinGalois.HarmonicCochainModel.classMapOfSphericalEigenAnyLevel_holds, ArtinGalois.HarmonicCochainModel.eigenclassHarmonicOfParts_holds, ArtinGalois.HarmonicCochainModel.harmonicSurjectiveOfParts_holds, ArtinGalois.HarmonicCochainModel.lowDegreeHarmonicVanishing_holds,
    ArtinGalois.HarmonicCochainModel.c3stab_holds, ArtinGalois.HarmonicCochainModel.harmonicDegreeOfParts_holds, ArtinGalois.HarmonicCochainModel.inflationComparison_holds, ArtinGalois.HarmonicCochainModel.core2Of3_holds,
    ArtinGalois.HarmonicCochainModel.cptEigRep_holds, ArtinGalois.HarmonicCochainModel.cptRepOf_holds, ArtinGalois.HarmonicCochainModel.eigX3_holds, ArtinGalois.HarmonicCochainModel.levConjH_holds,
    ArtinGalois.HarmonicCochainModel.nonEisM_holds, ArtinGalois.HarmonicCochainModel.harmonicCochain_eigenvectors_holds, ArtinGalois.HarmonicCochainModel.wtZero2_holds, ArtinGalois.HarmonicCochainModel.modelPart_finiteDimensional_holds,
    ArtinGalois.F3G.genLoc_holds, ArtinGalois.F3G.genTwist_holds, ArtinGalois.F3G.psiW_holds, ArtinGalois.F3G.selfDual_holds,
    ArtinGalois.CuspidalCohomologyInputs.algCen0Of_holds, ArtinGalois.CuspidalCohomologyInputs.algCenVOf_holds, ArtinGalois.CuspidalCohomologyInputs.coefficientModuleIsAlgebraic_holds, ArtinGalois.CuspidalCohomologyInputs.regularAlgebraicModelOfHasWeight_holds,
    ArtinGalois.CuspidalCohomologyInputs.flathOpenLevel_holds, ArtinGalois.CuspidalCohomologyInputs.eigensystemIsIsobaricForAll_holds, ArtinGalois.CuspidalCohomologyInputs.cuspidal_eigensystem_not_sum, ArtinGalois.CuspidalCohomologyInputs.sphEx2_holds,
    ArtinGalois.CuspidalOccurrence.burnsideSubalgebraEqTop_holds, ArtinGalois.CuspidalOccurrence.fixLocX_holds, ArtinGalois.CuspidalOccurrence.fixLoc_holds, ArtinGalois.CuspidalOccurrence.fixVec_holds,
    ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds, ArtinGalois.CuspidalOccurrence.levConj_holds, ArtinGalois.CuspidalOccurrence.locEx_holds, ArtinGalois.CuspidalOccurrence.locIrr_holds,
    ArtinGalois.CuspidalOccurrence.occurrenceOfLevelConjugation_holds, ArtinGalois.CuspidalOccurrence.occurrenceInLowestDegreeOfSome_holds, ArtinGalois.CuspidalOccurrence.cuspidalDescriptionOfOccurrence_holds, ArtinGalois.CuspidalOccurrence.sphLine_holds,
    ArtinGalois.CuspidalOccurrence.cuspFormWeightCompatibility_holds, ArtinGalois.CuspidalOccurrence.wtConv_holds, ArtinGalois.GlobalWhittakerIntegral.cuspI_holds, ArtinGalois.GlobalWhittakerIntegral.eqOf_holds,
    ArtinGalois.GlobalWhittakerIntegral.fourier_uniqueness_holds, ArtinGalois.GlobalWhittakerIntegral.globalWhittakerOfFourier_holds, ArtinGalois.GlobalWhittakerIntegral.adelicQuotientIntegralBasics_holds, ArtinGalois.GlobalWhittakerIntegral.linI_holds,
    ArtinGalois.GlobalWhittakerIntegral.whittakerNeZeroOfFourierUniqueness_holds, ArtinGalois.GlobalWhittakerIntegral.nonDeg_holds, ArtinGalois.GlobalWhittakerIntegral.shearI_holds, ArtinGalois.ConsequencesOfLocalLanglands.galoisSignOfLocalLanglands_holds,
    ArtinGalois.ConsequencesOfLocalLanglands.ordinaryLineOfLocalLanglands_holds, ArtinGalois.ConsequencesOfLocalLanglands.twoBlockLineOfLocalLanglands_holds, ArtinGalois.PrincipalSeriesJacquet.genericMonodromyZeroIsPrincipalSeries_holds, ArtinGalois.PrincipalSeriesJacquet.irreducibleMonodromyZero_holds,
    ArtinGalois.PrincipalSeriesJacquet.l4Done_holds, ArtinGalois.ParahoricJacquetModule.parahoricEigenspaceFinite_holds, ArtinGalois.ParahoricJacquetModule.invertiblePartIsoJacquetOfAdmissible_holds, ArtinGalois.ParahoricJacquetModule.heckeRestrictionBijectiveOfBruhat_holds,
    ArtinGalois.ParahoricJacquetModule.jacAdm_holds, ArtinGalois.FA.algAll_holds, ArtinGalois.FA.finite_extension_roots_holds, ArtinGalois.Fam.F10_gal.n_join_holds,
    ArtinGalois.Fam.F10_gal.trSeq_holds, ArtinGalois.Fam.AugmentationLimit.dedekindIndependencePowers_holds, ArtinGalois.Fam.AugmentationLimit.n_join_holds, ArtinGalois.Fam.AugmentationLimit.radSeq_holds,
    ArtinGalois.Fam.F11_one.n_join_holds, ArtinGalois.Fam.F11_one.pDense_holds, ArtinGalois.Fam.PointUniqueness.n_join_holds, ArtinGalois.Fam.PointSeparation.n_join2_holds,
    ArtinGalois.Fam.PointSeparation.heckeElementSeparatesFibre_holds, ArtinGalois.Fam.PointSeparation.approximantUniqueInFibre_holds, ArtinGalois.Fam.PointSeparation.etaleAtApproximantPoint_holds, ArtinGalois.Fam.HidaVanishing.n_join_holds,
    ArtinGalois.Fam.HidaVanishing.pCo_holds, ArtinGalois.Fam.HidaVanishing.rootsAreHeckeValues_holds, ArtinGalois.Fam.NearbyPoints.n_join_holds, ArtinGalois.Fam.NearbyPoints.nearEx_holds,
    ArtinGalois.Fam.NearbyPoints.nearSep_holds, ArtinGalois.Fam.UnramifiedIwasawaPoints.derivativeClearsDenominators_holds, ArtinGalois.Fam.UnramifiedIwasawaPoints.iwasawaPointExtension_holds, ArtinGalois.Fam.UnramifiedIwasawaPoints.tensorIntegrallyClosed_holds,
    ArtinGalois.Fam.UnramifiedIwasawaPoints.n_join_holds, ArtinGalois.Fam.UnramifiedIwasawaPoints.pDenseW_holds, ArtinGalois.Fam.HidaExistenceSeparation.n_join_holds, ArtinGalois.Fam.HidaExistenceSeparation.twistedNonvanishingTowers_holds,
    ArtinGalois.Fam.FixedComponentDescentParts.n_join_holds, ArtinGalois.Fam.FixedComponentDescentParts.pFix_holds, ArtinGalois.Fam.FixedComponentDescentParts.pLoc_holds, ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.n_join_holds,
    ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.pBd_holds, ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.pLoc_holds, ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.pTr_holds, ArtinGalois.Fam.F12_one.n_join_holds,
    ArtinGalois.Fam.F12_one.p_cont_holds, ArtinGalois.Fam.F12_one.nonvanishingAtFiniteOrderPoint_holds, ArtinGalois.Fam.F12_three.coefficientExtensionGeneration_holds, ArtinGalois.Fam.F12_three.n_Lev_holds,
    ArtinGalois.Fam.F12_three.minimalPolynomialTheorem_holds, ArtinGalois.Fam.F12_three.separationAboveOriginTheorem_holds, ArtinGalois.Fam.F12_three.n_join2_holds, ArtinGalois.Fam.F12_zero.n_join_holds,
    ArtinGalois.Fam.CyclicDescentUnramified.n_join_holds, ArtinGalois.Fam.TwistedEulerPolynomials₂.n_join_holds, ArtinGalois.Fam.TwistedEulerPolynomials₂.anchorIsClassical_holds, ArtinGalois.Fam.TwistedEulerPolynomials₂.qLoc_holds,
    ArtinGalois.Fam.TwistedEulerPolynomials₂.qUniq_holds, ArtinGalois.Fam.TwistedEulerPolynomials₂.qUnr_holds, ArtinGalois.Fam.CyclicDescentLevel.n_join_holds, ArtinGalois.Fam.CyclicDescentLevel.qLev_holds,
    ArtinGalois.Fam.CyclicDescentHeckeAlgebra.n_join_holds, ArtinGalois.Fam.CyclicDescentHeckeAlgebra.pFrac_holds, ArtinGalois.Fam.CyclicDescentOldform.n_join_holds, ArtinGalois.Fam.CyclicDescentOldform.blocksDescend_holds,
    ArtinGalois.Fam.CyclicDescentOldform.ordinarityDescends_holds, ArtinGalois.Fam.CharacterContinuity.n_lim_holds, ArtinGalois.Fam.CharacterContinuity.pAxFrob_holds, ArtinGalois.Fam.ShiftedDatumTransfer.qCmp_holds,
    ArtinGalois.Fam.ConjugateForm.n_join_holds, ArtinGalois.Fam.ConjugateForm.pBlk_holds, ArtinGalois.Fam.ConjugateForm.pLev_holds, ArtinGalois.Fam.ConjugateForm.pOrd_holds,
    ArtinGalois.Fam.ConjugateForm.pSat_holds, ArtinGalois.Fam.WeightGaloisAction.n_coord_holds, ArtinGalois.Fam.WeightGaloisAction.n_sig_holds, ArtinGalois.Fam.WeightGaloisAction.pD_holds,
    ArtinGalois.Fam.WeightGaloisAction.pNorm_holds, ArtinGalois.Fam.WeightGaloisAction.pTorsor_holds, ArtinGalois.Fam.WeightGaloisAction.rankinSelbergTowerBounds_holds, ArtinGalois.Fam.F8B_hk2.heckeCharTrivialOfAlmostAll_holds,
    ArtinGalois.Fam.F8B_hk2.n_j2_holds, ArtinGalois.Fam.F8B_hk2.n_j4_holds, ArtinGalois.Fam.F8E_7c.universalEisensteinPointVanishing_holds, ArtinGalois.Fam.F8E_7c.universalHomotopyOperatorsFinite_holds,
    ArtinGalois.Fam.F8E_7c.universalLevelPointsIntegralAndLimits_holds, ArtinGalois.Fam.F8E_7c.n_join_holds, ArtinGalois.Fam.FAsmB.axisWeightMapOfAutomorphicInputs_holds, ArtinGalois.Fam.FAsmB.automorphicInputsOfKnown_holds,
    ArtinGalois.Fam.FAsmB.basicConclusionOfAutomorphicInputs_holds, ArtinGalois.Fam.SecondComposition.j2_holds, ArtinGalois.Fam.SecondHypotheses.c_11_holds, ArtinGalois.Fam.SecondHypotheses.c_120_holds,
    ArtinGalois.Fam.SecondHypotheses.c_121a_holds, ArtinGalois.Fam.SecondHypotheses.fixedComponentDescentBothForms_holds, ArtinGalois.Fam.FamilyFirstConclusionClosed.familyFirstConclusion_holds, ArtinGalois.Fam.FamilyFrobeniusConclusion.xFrobF_holds,
    ArtinGalois.Fam.Intg.latFin_holds, ArtinGalois.Fam.aInt0c_holds, ArtinGalois.Fam.aIntS_holds, ArtinGalois.Fam.aInt_holds,
    ArtinGalois.Fam.adUniqEx_holds, ArtinGalois.Fam.coefficientRingProperties_holds, ArtinGalois.Fam.bernLocInN_holds, ArtinGalois.Fam.regularAlgebraicVectorSameSatake_holds,
    ArtinGalois.Fam.c3d_holds, ArtinGalois.Fam.cTransc_holds, ArtinGalois.Fam.canHypN2_holds, ArtinGalois.Fam.canHypTrN_holds,
    ArtinGalois.Fam.canonExN_holds, ArtinGalois.Fam.cenNorm_holds, ArtinGalois.Fam.comparisonFinOrderOfControl_holds, ArtinGalois.Fam.levelComparisonOfInclusion_holds,
    ArtinGalois.Fam.cmpHInN_holds, ArtinGalois.Fam.cmpInN3_holds, ArtinGalois.Fam.complexPointComparisonOfOperators_holds, ArtinGalois.Fam.leviOperatorMatchOfComparison_holds,
    ArtinGalois.Fam.levelZeroComparisonOfFiniteModel_holds, ArtinGalois.Fam.complexGaloisComparisonOfExtension_holds, ArtinGalois.Fam.complexHeckeComparisonOfPoint_holds, ArtinGalois.Fam.cmpQCofH_holds,
    ArtinGalois.Fam.padicHeckeComparisonOfFiniteModel_holds, ArtinGalois.Fam.padicGaloisComparisonOfFiniteModel_holds, ArtinGalois.Fam.leviComparisonOfFiniteModel_holds, ArtinGalois.Fam.productLevelComparisonOfWeight_holds,
    ArtinGalois.Fam.cohomologyEigenspaceAtPoint_holds, ArtinGalois.Fam.convOpR_holds, ArtinGalois.Fam.core_holds, ArtinGalois.Fam.countInN5_holds,
    ArtinGalois.Fam.countOpsN4_holds, ArtinGalois.Fam.ordinaryControlOfParts_holds, ArtinGalois.Fam.hidaControlIntegralForm_holds, ArtinGalois.Fam.integralFormComparisonOfWeight_holds,
    ArtinGalois.Fam.productLevelRestriction_holds, ArtinGalois.Fam.tensorModelIsAlgebraicForm_holds, ArtinGalois.Fam.degDecN_holds, ArtinGalois.Fam.degTrN_holds,
    ArtinGalois.Fam.existsEisensteinPolynomial_holds, ArtinGalois.Fam.f0_join_holds, ArtinGalois.Fam.toralBaseChangeOfLocalCorrespondence_holds, ArtinGalois.Fam.anchorFamilyTheoremOfParts_holds,
    ArtinGalois.Fam.normalisationOfNormalWhereEtale_holds, ArtinGalois.Fam.anchorFamilyUniqueOfInputs_holds, ArtinGalois.Fam.anchorFamilyWithNormalisationOfParts_holds, ArtinGalois.Fam.denseClassicalOfInputs_holds,
    ArtinGalois.Fam.familyToralOfRankConstancy_holds, ArtinGalois.Fam.nonAbelianPointTheoremReduction_holds, ArtinGalois.Fam.localMinimalModelOfReduction_holds, ArtinGalois.Fam.minimalModelDegreeBound_holds,
    ArtinGalois.Fam.minimalModelHeckeRelations_holds, ArtinGalois.Fam.limitModelOfUniqueBounded_holds, ArtinGalois.Fam.minimalModelUnique_holds, ArtinGalois.Fam.iwasawaCompleteForOpenIdeals_holds,
    ArtinGalois.Fam.interpolatingComplexOfLocalModels_holds, ArtinGalois.Fam.resCorOfGaloisPermutation_holds, ArtinGalois.Fam.directSummandOfUniformizers_holds, ArtinGalois.Fam.fittingDecompositionAssembly_holds,
    ArtinGalois.Fam.directSummandOfParts_holds, ArtinGalois.Fam.lowDegreeCohomologyOfComparison_holds, ArtinGalois.Fam.occurrenceClosedStatement_holds, ArtinGalois.Fam.occurringPointsClosedOfGeneral_holds,
    ArtinGalois.Fam.simplePointLiftingOfPieces_holds, ArtinGalois.Fam.etaleComponentOfUnibranch_holds, ArtinGalois.Fam.simplePointFamilyImplication_holds, ArtinGalois.Fam.recognitionOfClosedPoints_holds,
    ArtinGalois.Fam.invariantForms_simple_good_holds, ArtinGalois.Fam.goodPointEisensteinImplication_holds, ArtinGalois.Fam.goodPointFamilyImplication_holds, ArtinGalois.Fam.levelZeroModelMatchingFinOrder_holds,
    ArtinGalois.Fam.fMMod0cF_holds, ArtinGalois.Fam.fMModL_holds, ArtinGalois.Fam.fMModN2_holds, ArtinGalois.Fam.naturalModelFinOrderOfMatching_holds,
    ArtinGalois.Fam.naturalFiniteModelOfParts_holds, ArtinGalois.Fam.fMNatHN_holds, ArtinGalois.Fam.fMNatH_holds, ArtinGalois.Fam.naturalModelLevelsFunctorial_holds,
    ArtinGalois.Fam.fMNatM_holds, ArtinGalois.Fam.naturalBothMapsOfShapiro_holds, ArtinGalois.Fam.fMNatSum_holds, ArtinGalois.Fam.fMOpen_holds,
    ArtinGalois.Fam.fMOpsBC_holds, ArtinGalois.Fam.ringOperatorsOfBaseChange_holds, ArtinGalois.Fam.finCc_holds, ArtinGalois.Fam.finHN_holds,
    ArtinGalois.Fam.finiteModelFinOrderOfComparison_holds, ArtinGalois.Fam.finiteModelOfEmbedding_holds, ArtinGalois.Fam.finModel0cS_holds, ArtinGalois.Fam.leviFiniteModelOfMatching_holds,
    ArtinGalois.Fam.finiteModelOfFiniteCochains_holds, ArtinGalois.Fam.finiteModelOfUniformLevel_holds, ArtinGalois.Fam.formDim_holds, ArtinGalois.Fam.gKDual_holds,
    ArtinGalois.Fam.galKInv_holds, ArtinGalois.Fam.galP3_holds, ArtinGalois.Fam.galStabIn_holds, ArtinGalois.Fam.galVRep_holds,
    ArtinGalois.Fam.genTw_holds, ArtinGalois.Fam.h0_bernstein_maximalCompact_holds, ArtinGalois.Fam.h0_trivial_galois_action_holds, ArtinGalois.Fam.galois_hecke_commute_up_to_homotopy,
    ArtinGalois.Fam.galoisMulOfPermUnique_holds, ArtinGalois.Fam.h0_hmul_N_holds, ArtinGalois.Fam.isobaric_levelZero_holds, ArtinGalois.Fam.isobaric_higherLevel_holds,
    ArtinGalois.Fam.levelZero_finiteOrder_point_holds, ArtinGalois.Fam.oldformPropertyOfStrongMultOne_holds, ArtinGalois.Fam.h0_toral_N2_holds, ArtinGalois.Fam.h9CmpN3_holds,
    ArtinGalois.Fam.h9LvlN_holds, ArtinGalois.Fam.h9_iso_N2_holds, ArtinGalois.Fam.operators_on_line_holds, ArtinGalois.Fam.heckeHomN_holds,
    ArtinGalois.Fam.heckeX_holds, ArtinGalois.Fam.faithfulActionOfAffineWeyl_holds, ArtinGalois.Fam.heckeLineOfLocalGlobal_holds, ArtinGalois.Fam.selectedGlobalOfComparison_holds,
    ArtinGalois.Fam.selectedLineEigencharOfGlobal_holds, ArtinGalois.Fam.localParameterTwoBlocks_holds, ArtinGalois.Fam.heckeProductOfLocalBijection_holds, ArtinGalois.Fam.selectedIndependentOfLLC_holds,
    ArtinGalois.Fam.convolutionIdentityOfFaithful_holds, ArtinGalois.Fam.heckeIrreducibleOfLocalLines_holds, ArtinGalois.Fam.localHeckeActionOfComparison_holds, ArtinGalois.Fam.heckeLocalNonzeroOfCohomology_holds,
    ArtinGalois.Fam.heckeLocalOfComparison_holds, ArtinGalois.Fam.idPhiN2_holds, ArtinGalois.Fam.inUnr_holds, ArtinGalois.Fam.local_operator_injective,
    ArtinGalois.Fam.centralCharacterIntegral_holds, ArtinGalois.Fam.eigenvalueIntegralOfLattice_holds, ArtinGalois.Fam.twistedIntegralityOfIntegrality_holds, ArtinGalois.Fam.integralityOfCentralAndEigenvalue_holds,
    ArtinGalois.Fam.iotaTrH_holds, ArtinGalois.Fam.formPointUnique_holds, ArtinGalois.Fam.anchorPointOfInputs_holds, ArtinGalois.Fam.toralParameterOfSupportToral_holds,
    ArtinGalois.Fam.l3b_holds, ArtinGalois.Fam.levelStabiliserTypeFPInfinity_holds, ArtinGalois.Fam.summandDataBaseChange_holds, ArtinGalois.Fam.simplePointSummandProperty_holds,
    ArtinGalois.Fam.unobstructedDifferentialVanishes_holds, ArtinGalois.Fam.summandFibresOfZeroDifferential_holds, ArtinGalois.Fam.idempotentOfGaloisAction_holds, ArtinGalois.Fam.idempotentImageLocallyFree_holds,
    ArtinGalois.Fam.existsMinimalModelOfSummand_holds, ArtinGalois.Fam.heckeChainMapsSpanEnd_holds, ArtinGalois.Fam.summandCharacterAndVanishing_holds, ArtinGalois.Fam.patternMatrixRingHom_holds,
    ArtinGalois.Fam.existsRankPatternAtPoint_holds, ArtinGalois.Fam.coprimeFactorizationEtaleLift_holds, ArtinGalois.Fam.localMinimalModelOfComplex_holds, ArtinGalois.Fam.etaleDescentAlongEtale_holds,
    ArtinGalois.Fam.separableResidueExtEtaleLift_holds, ArtinGalois.Fam.heckeSupportFiniteOverBase_holds, ArtinGalois.Fam.etaleBaseChangeReduced_holds, ArtinGalois.Fam.etaleOverNormalUnibranch_holds,
    ArtinGalois.Fam.boundedSeqSimpleRootLift_holds, ArtinGalois.Fam.l7b_holds, ArtinGalois.Fam.galoisActsOnHeckeAlgebra_holds, ArtinGalois.Fam.lem5A_holds,
    ArtinGalois.Fam.levelLoweringOfInclusion_holds, ArtinGalois.Fam.levIncl_holds, ArtinGalois.Fam.finiteFamilyLimitIsoReduction_holds, ArtinGalois.Fam.limM_holds,
    ArtinGalois.Fam.locBridge2N_holds, ArtinGalois.Fam.locIrr_holds, ArtinGalois.Fam.locPosEx_holds, ArtinGalois.Fam.localTraceOfPrincipalSeries_holds,
    ArtinGalois.Fam.locTrInN_holds, ArtinGalois.Fam.minRed_holds, ArtinGalois.Fam.affineWeylFaithfulAction_holds, ArtinGalois.Fam.sphericalHeckeOperatorsCommute_holds,
    ArtinGalois.Fam.positiveOperatorsCommute_holds, ArtinGalois.Fam.upOperatorsCommuteForUniformisers_holds, ArtinGalois.Fam.weylDataExist_holds, ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds,
    ArtinGalois.Fam.levelHasTorsionFreeFactorAllBases_holds, ArtinGalois.Fam.levelActionOnCoefficientsExistsAllBases_holds, ArtinGalois.Fam.galoisActsAtLargeLevel_holds, ArtinGalois.Fam.heckeAlgebraOperatorsExistAllBases_holds,
    ArtinGalois.Fam.positiveOperatorsExistAllBases_holds, ArtinGalois.Fam.sphericalHeckeOperatorsExistAllBases_holds, ArtinGalois.Fam.upOperatorsExistAllBases_holds, ArtinGalois.Fam.distinctPlacesCommuteAllBases_holds,
    ArtinGalois.Fam.densityImplication_holds, ArtinGalois.Fam.weightRingImplication_holds, ArtinGalois.Fam.heckeBaseChangeTheorems_holds, ArtinGalois.Fam.towerImplication_holds,
    ArtinGalois.Fam.baseChangeUnramifiedOfMultOne_holds, ArtinGalois.Fam.baseChangeAtInfinityOfMultOne_holds₂, ArtinGalois.Fam.sliceCompleteLocal_holds, ArtinGalois.Fam.sliceExistenceAndDensity_holds,
    ArtinGalois.Fam.sliceBasicProperties_holds, ArtinGalois.Fam.fixedComponentBaseChangeOfParts_holds, ArtinGalois.Fam.cyclicDescent_holds, ArtinGalois.Fam.limitEigensystemImplication_holds,
    ArtinGalois.Fam.simplePointUniqueComponentImplication_holds, ArtinGalois.Fam.cyclic_baseChange_holds, ArtinGalois.Fam.baseChangeLocalOfFiniteInfinite_holds, ArtinGalois.Fam.heckeCharOfUnramifiedAlmostEverywhere_holds,
    ArtinGalois.Fam.n_InTor_holds, ArtinGalois.Fam.n_InTw_holds, ArtinGalois.Fam.dihedralInduction_nonAbelian, ArtinGalois.Fam.normalWhereEtaleOfIwasawa_holds,
    ArtinGalois.Fam.null_ex_holds, ArtinGalois.Fam.occurrenceOfFinOrderPointOperators_holds, ArtinGalois.Fam.opPin_holds, ArtinGalois.Fam.opUnifF_holds,
    ArtinGalois.Fam.openFin_holds, ArtinGalois.Fam.opsComm0c_holds, ArtinGalois.Fam.opsEx0c_holds, ArtinGalois.Fam.opsPMF2_holds,
    ArtinGalois.Fam.phiMatchesHeckeAlgebraAtPoint_holds, ArtinGalois.Fam.phiMatchesTOperatorsAtPoint_holds, ArtinGalois.Fam.phiMatchesUOperatorsAtPoint_holds, ArtinGalois.Fam.permUniqEx_holds,
    ArtinGalois.Fam.phiModA_holds, ArtinGalois.Fam.phiW_holds, ArtinGalois.Fam.productLevelAtPoint_holds, ArtinGalois.Fam.ptCuspN5_holds,
    ArtinGalois.Fam.pointCohomologyOfFinOrderPointOperators_holds, ArtinGalois.Fam.quoPS_holds, ArtinGalois.Fam.rankBound_holds, ArtinGalois.Fam.rkConn_holds,
    ArtinGalois.Fam.rankLimitConstancyOfInputs_holds, ArtinGalois.Fam.ordinaryLocalLineOrZero_holds, ArtinGalois.Fam.twoBlockLocalLineOrZero_holds, ArtinGalois.Fam.sgnCmpN7_holds,
    ArtinGalois.Fam.naturalShapiro_holds, ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds, ArtinGalois.Fam.uniqueComplexParameter_holds, ArtinGalois.Fam.sphGenN0_holds,
    ArtinGalois.Fam.sphUnr_holds, ArtinGalois.Fam.splitSupp_holds, ArtinGalois.Fam.sum3N3_holds, ArtinGalois.Fam.sumAlgL_holds,
    ArtinGalois.Fam.suppTor_holds, ArtinGalois.Fam.torDimOf_holds, ArtinGalois.Fam.uCommP_holds, ArtinGalois.Fam.unramifiedHeckeOfSpherical_holds,
    ArtinGalois.Fam.unrPar_holds, ArtinGalois.Fam.resCorNormalizedOfHeckeHom_holds, ArtinGalois.Fam.uOperatorUniformizerChange_holds, ArtinGalois.Fam.vSStab_holds,
    ArtinGalois.CyclicBaseChangeInputs.bruhat_holds, ArtinGalois.RCt.parDAll_holds, ArtinGalois.ArchimedeanStandardDatum.cohN_holds, ArtinGalois.ArchimedeanStandardDatum.gNEx_holds,
    ArtinGalois.ArchimedeanStandardDatum.psiN_holds, ArtinGalois.ArchimedeanStandardDatum.wignerLemmaHarmonicForms_holds, ArtinGalois.ArchimedeanStandardDatum.wtN_holds, ArtinGaloisProofs.ShiftedDatumTransfer.join,
    ArtinGaloisProofs.F8E_7a.l7a, ArtinGaloisProofs.F8E_7a.l7s, ArtinGaloisProofs.BernsteinLocalCosetScaling.bernLocW_of, ArtinGaloisProofs.c1.modelExistsIntegralLevel_of_wtZero2,
    ArtinGaloisProofs.RationalComparisonGluing.glue, ArtinGaloisProofs.RankStepAssembly.glue, ArtinGaloisProofs.LocalModelInverseLimit.top, ArtinGaloisProofs.f7_73r.main,
    ArtinGaloisProofs.fmc0.core, ArtinGaloisProofs.ModelOperatorEquivalence.fMOpsA_of, ArtinGaloisProofs.GenericLocalComponent.genOf_aux, ArtinGaloisProofs.BernsteinBlockIdempotentAction.H0_bern_of,
    ArtinGaloisProofs.FormOccurrence.H0_form_of, ArtinGaloisProofs.FormOccurrence.muZero_holds, ArtinGaloisProofs.HeckeUnitHomotopy.hone, ArtinGaloisProofs.GenEigenSign.sign_of,
    ArtinGaloisProofs.TraceConstantInCoefficients.trace_constant_of_inputs, ArtinGaloisProofs.HeckeTraceComparison.H9_tr_of, ArtinGaloisProofs.HeckeMonomialRestriction.hkResAsm, ArtinGaloisProofs.LocalHeckeAction.localHecke_of_convolution_operators,
    ArtinSoluble.X.Fr.exists_isL]
  have up : ArtinGalois.Fam.Up := by simp only [h]
  constructor
  · intros; apply up.2; assumption
  all_goals simp only [h]
theorem _root_.ArtinSoluble.Main.Partner.F : type_of% (@_root_.ArtinSoluble.Main.Partner.F_type _) := @_root_.ArtinSoluble.Main.Partner.F_proof

end ArtinSoluble
