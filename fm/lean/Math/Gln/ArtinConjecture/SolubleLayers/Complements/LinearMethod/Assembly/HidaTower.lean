import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.HidaTower
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Families
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LevelComparison
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace ArtinSoluble
open L.PatchedFamilies L.Fam
theorem L.Nodes.TowHida_holds : ArtinGalois.FiniteOrderLevelPoints.TowHida := by
  chain% [Main.Partner.F, L.Fam.Partner.moreF, Partner.latF, Partner.levF, ArtinGalois.Fam.towerImplication_holds,
    ArtinSoluble.L.Nodes.Tower.hidaTowerDatumForms_datForm, ArtinSoluble.X.Fr.towHida_of,
    ArtinSoluble.X.Clozel.a2o, ArtinSoluble.X.Clozel.frN,
    ArtinSoluble.X.D9.isotypicOfSameSpace_holds, ArtinSoluble.X.F3.harmonicCochain_flath_isomorphism, ArtinSoluble.X.F3.harmonic_compactSupport_pairing, ArtinSoluble.X.d8.X2_holds,
    ArtinGalois.HarmonicCochainModel.classMapClausesForAll_holds, ArtinGalois.HarmonicCochainModel.classMapOfSphericalEigenAnyLevel_holds, ArtinGalois.HarmonicCochainModel.eigenclassHarmonicOfParts_holds, ArtinGalois.HarmonicCochainModel.harmonicSurjectiveOfParts_holds,
    ArtinGalois.HarmonicCochainModel.lowDegreeHarmonicVanishing_holds, ArtinGalois.HarmonicCochainModel.c3stab_holds, ArtinGalois.HarmonicCochainModel.harmonicDegreeOfParts_holds, ArtinGalois.HarmonicCochainModel.inflationComparison_holds,
    ArtinGalois.HarmonicCochainModel.core2Of3_holds, ArtinGalois.HarmonicCochainModel.cptEigRep_holds, ArtinGalois.HarmonicCochainModel.cptRepOf_holds, ArtinGalois.HarmonicCochainModel.eigX3_holds,
    ArtinGalois.HarmonicCochainModel.levConjH_holds, ArtinGalois.HarmonicCochainModel.nonEisM_holds, ArtinGalois.HarmonicCochainModel.harmonicCochain_eigenvectors_holds, ArtinGalois.HarmonicCochainModel.wtZero2_holds,
    ArtinGalois.HarmonicCochainModel.modelPart_finiteDimensional_holds, ArtinGalois.F3G.genLoc_holds, ArtinGalois.F3G.genOf_holds, ArtinGalois.F3G.genTwist_holds,
    ArtinGalois.F3G.psiW_holds, ArtinGalois.F3G.selfDual_holds, ArtinGalois.CuspidalCohomologyInputs.coefficientModuleIsAlgebraic_holds, ArtinGalois.CuspidalCohomologyInputs.regularAlgebraicModelOfHasWeight_holds,
    ArtinGalois.CuspidalCohomologyInputs.cuspidal_eigensystem_not_sum, ArtinGalois.CuspidalCohomologyInputs.cuspidalCohomologyInputsAll_holds, ArtinGalois.CuspidalOccurrence.burnsideSubalgebraEqTop_holds, ArtinGalois.CuspidalOccurrence.fixLocX_holds,
    ArtinGalois.CuspidalOccurrence.fixLoc_holds, ArtinGalois.CuspidalOccurrence.fixVec_holds, ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds, ArtinGalois.CuspidalOccurrence.levConj_holds,
    ArtinGalois.CuspidalOccurrence.locEx_holds, ArtinGalois.CuspidalOccurrence.locIrr_holds, ArtinGalois.CuspidalOccurrence.occurrenceOfLevelConjugation_holds, ArtinGalois.CuspidalOccurrence.occurrenceInLowestDegreeOfSome_holds,
    ArtinGalois.CuspidalOccurrence.cuspidalDescriptionOfOccurrence_holds, ArtinGalois.CuspidalOccurrence.sphLine_holds, ArtinGalois.CuspidalOccurrence.cuspFormWeightCompatibility_holds, ArtinGalois.CuspidalOccurrence.wtConv_holds,
    ArtinGalois.GlobalWhittakerIntegral.cuspI_holds, ArtinGalois.GlobalWhittakerIntegral.eqOf_holds, ArtinGalois.GlobalWhittakerIntegral.fourier_uniqueness_holds, ArtinGalois.GlobalWhittakerIntegral.adelicQuotientIntegralBasics_holds,
    ArtinGalois.GlobalWhittakerIntegral.linI_holds, ArtinGalois.GlobalWhittakerIntegral.whittakerNeZeroOfFourierUniqueness_holds, ArtinGalois.GlobalWhittakerIntegral.nonDeg_holds, ArtinGalois.GlobalWhittakerIntegral.shearI_holds,
    ArtinGalois.ConsequencesOfLocalLanglands.ordinaryLineOfLocalLanglands_holds, ArtinGalois.ConsequencesOfLocalLanglands.twoBlockLineOfLocalLanglands_holds, ArtinGalois.Fam.Intg.latFin_holds, ArtinGalois.Fam.aInt_holds,
    ArtinGalois.Fam.levelComparisonOfInclusion_holds, ArtinGalois.Fam.cmpInN3_holds, ArtinGalois.Fam.complexPointComparisonOfOperators_holds, ArtinGalois.Fam.complexHeckeComparisonOfPoint_holds,
    ArtinGalois.Fam.cmpQCofH_holds, ArtinGalois.Fam.fibreComparisonOfFiniteModel_holds, ArtinGalois.Fam.cohomologyEigenspaceAtPoint_holds, ArtinGalois.Fam.core_holds,
    ArtinGalois.Fam.countInN5_holds, ArtinGalois.Fam.countOpsN4_holds, ArtinGalois.Fam.localMinimalModelOfReduction_holds, ArtinGalois.Fam.minimalModelDegreeBound_holds,
    ArtinGalois.Fam.minimalModelHeckeRelations_holds, ArtinGalois.Fam.limitModelOfUniqueBounded_holds, ArtinGalois.Fam.minimalModelUnique_holds, ArtinGalois.Fam.iwasawaCompleteForOpenIdeals_holds,
    ArtinGalois.Fam.interpolatingComplexOfLocalModels_holds, ArtinGalois.Fam.lowDegreeCohomologyOfComparison_holds, ArtinGalois.Fam.fMModN2_holds, ArtinGalois.Fam.naturalFiniteModelOfParts_holds,
    ArtinGalois.Fam.fMNatHN_holds, ArtinGalois.Fam.fMNatH_holds, ArtinGalois.Fam.naturalModelLevelsFunctorial_holds, ArtinGalois.Fam.fMNatM_holds,
    ArtinGalois.Fam.naturalBothMapsOfShapiro_holds, ArtinGalois.Fam.fMNatSum_holds, ArtinGalois.Fam.fMOpen_holds, ArtinGalois.Fam.finiteModelOperatorsOfRing_holds,
    ArtinGalois.Fam.fMOpsBC_holds, ArtinGalois.Fam.ringOperatorsOfBaseChange_holds, ArtinGalois.Fam.finCc_holds, ArtinGalois.Fam.finiteModelOfFiniteCochains_holds,
    ArtinGalois.Fam.finiteModelOfUniformLevel_holds, ArtinGalois.Fam.gKDual_holds, ArtinGalois.Fam.galStabIn_holds, ArtinGalois.Fam.genTw_holds,
    ArtinGalois.Fam.heckeX_holds, ArtinGalois.Fam.centralCharacterIntegral_holds, ArtinGalois.Fam.eigenvalueIntegralOfLattice_holds, ArtinGalois.Fam.twistedIntegralityOfIntegrality_holds,
    ArtinGalois.Fam.integralityOfCentralAndEigenvalue_holds, ArtinGalois.Fam.iotaTrH_holds, ArtinGalois.Fam.levelStabiliserTypeFPInfinity_holds, ArtinGalois.Fam.lem5A_holds,
    ArtinGalois.Fam.levIncl_holds, ArtinGalois.Fam.finiteFamilyLimitIsoReduction_holds, ArtinGalois.Fam.limM_holds, ArtinGalois.Fam.minRed_holds,
    ArtinGalois.Fam.sphericalHeckeOperatorsCommute_holds, ArtinGalois.Fam.positiveOperatorsCommute_holds, ArtinGalois.Fam.upOperatorsCommuteForUniformisers_holds, ArtinGalois.Fam.levelSubgroupOpenCompactAllBases_holds,
    ArtinGalois.Fam.levelHasTorsionFreeFactorAllBases_holds, ArtinGalois.Fam.levelActionOnCoefficientsExistsAllBases_holds, ArtinGalois.Fam.galoisActsAtLargeLevel_holds, ArtinGalois.Fam.heckeAlgebraOperatorsExistAllBases_holds,
    ArtinGalois.Fam.positiveOperatorsExistAllBases_holds, ArtinGalois.Fam.sphericalHeckeOperatorsExistAllBases_holds, ArtinGalois.Fam.upOperatorsExistAllBases_holds, ArtinGalois.Fam.distinctPlacesCommuteAllBases_holds,
    ArtinGalois.Fam.opPin_holds, ArtinGalois.Fam.opUnifF_holds, ArtinGalois.Fam.openFin_holds, ArtinGalois.Fam.opsPMF2_holds,
    ArtinGalois.Fam.phiMatchesHeckeAlgebraAtPoint_holds, ArtinGalois.Fam.phiMatchesTOperatorsAtPoint_holds, ArtinGalois.Fam.phiMatchesUOperatorsAtPoint_holds, ArtinGalois.Fam.phiModA_holds,
    ArtinGalois.Fam.productLevelAtPoint_holds, ArtinGalois.Fam.ordinaryLocalLineOrZero_holds, ArtinGalois.Fam.twoBlockLocalLineOrZero_holds, ArtinGalois.Fam.naturalShapiro_holds,
    ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds, ArtinGalois.Fam.sumAlgL_holds, ArtinGalois.Fam.uCommP_holds, ArtinGalois.Fam.vSStab_holds,
    ArtinGalois.RCt.hWD_holds, ArtinGalois.RCt.parDAll_holds, ArtinGalois.ArchimedeanStandardDatum.cuspN_holds, ArtinGalois.ArchimedeanStandardDatum.gNEx_holds,
    ArtinGalois.ArchimedeanStandardDatum.psiN_holds, ArtinGalois.ArchimedeanStandardDatum.wignerLemmaHarmonicForms_holds, ArtinGalois.HidaTowerFiniteness.dimPos_holds, ArtinGalois.HidaTowerFiniteness.normFin_holds,
    ArtinGalois.HidaTowerFiniteness.strongMultiplicityOne_unramified_holds, ArtinGalois.StrongMultiplicityOneWeights.strongMultiplicityOne_weights_holds, ArtinGalois.ApproximantBaseChange.approximantFormsAll_holds, ArtinGalois.ApproximantBaseChange.baseChangeConverseAll_holds,
    ArtinGalois.ApproximantBaseChange.baseChangeFormAll_holds, ArtinGalois.IwasawaAlgebraFiniteness.iwasawaFiniteOverFiniteIndex_holds, ArtinGalois.ReachedDataRamification.towImFinD_holds, ArtinGalois.ReachedDataRamification.towImFin_holds,
    ArtinGalois.IntegralGeneratorsFiniteness.coefficientExtensionFiniteSpan_holds, ArtinGaloisProofs.c1.modelExistsIntegralLevel_of_wtZero2, ArtinGaloisProofs.LocalModelInverseLimit.top, ArtinGaloisProofs.fmc0.core,
    ArtinGaloisProofs.GlobalWhittakerFunctional.glob_of, ArtinGaloisProofs.LevelMatchingDescent.reduce, ArtinGaloisProofs.sum3n3.main, ArtinSoluble.X.Fr.exists_isL]
end ArtinSoluble

