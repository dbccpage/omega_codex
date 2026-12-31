import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.Main
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedCharacter.LocalStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.Main
import Gln.ArtinConjecture.GaloisFields.Families.Coefficients.Main
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.ConclusionAtPoints
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.QuadraticField
import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.Main
import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.Determinant
import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.Frobenius
import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.SingleMember
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.Main
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicHeckeCharacters.Algebraicity
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.WeilFrobenius
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.GaloisImage
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.Density
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.InducedPlace
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.HeckeCharacter
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.AwayFromP
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.AutomorphicInduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.SpectralNorm
import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticCharacters.Evaluation
import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticCharacters.LocalCharacter
import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticCharacters.SmallPrimes
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.SatakeParameter
import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.CoreMain
import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.DistinctBlocks
import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.SmallEmbeddings
import Gln.ArtinConjecture.GaloisFields.Families.AxisWeight.EtaSmallPlaces
import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.EtaMain
import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.NumberFieldOfValues
import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.Main
import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.HeckeMain
import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.GeneratorOrder
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.Main
import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.Main
import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.Main
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.CMField
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.ElementChoice
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.TraceContinuity
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.DedekindIndependence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.PowerSumOrder
import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.BasePointTrivialCharacter
import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.BasePointCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.Chain
import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.TwistFixedSatake
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.BaseCase
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.Induction
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.InductionStep
import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.ExactTwist
import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.CuspidalSystem
import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.TwistedForm
import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.PowerSeriesLift
import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.SubfieldData
import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.Main
import Gln.ArtinConjecture.GaloisFields.Families.GaloisInvariance.TrivialAction
import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.Blocks
import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.Ordinary
import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.Existence
import Gln.ArtinConjecture.GaloisFields.Parts.Part05
import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.Main
import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.Main
import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.TwistedPoint
import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.LimitStability
import Gln.ArtinConjecture.GaloisFields.Families.FixedComponent.Main
import Gln.ArtinConjecture.GaloisFields.Algebra.FiniteExtensions.Degree
import Gln.ArtinConjecture.GaloisFields.Algebra.FiniteExtensions.NormalTensorProduct
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Main
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.Main
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.Main
import Gln.ArtinConjecture.GaloisFields.Families.LimitPoints.Main
import Gln.ArtinConjecture.GaloisFields.Families.ScalarOperators.Main
import Gln.ArtinConjecture.GaloisFields.Families.Polarisation.Main
import Gln.ArtinConjecture.GaloisFields.Families.TraceLimitMap.Main
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.Main
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.Chebotarev
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.Frobenius
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.LimitOfAvatars
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.FiniteOrder
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.FinitenessAndCongruence
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.Ramification
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterTriviality
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.FlatnessAndConductor
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.HeightOne
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.Main
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.Reducedness
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.ResidualReducedness
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.HypersurfaceReducedness
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.ConjugationAndBaseChange
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.Main
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.Main
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.LevelCharacters
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.HenselLifting
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.LevelAndLimit
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.FieldExtension
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.Descent
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.Lift
import Gln.ArtinConjecture.GaloisFields.Families.GermAtOrigin.Main
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.LevelIndependence
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.Main
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.BasePoint
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.AuxiliaryFamily
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.Uniqueness
import Gln.ArtinConjecture.GaloisFields.Assembly.HidaFamilies.FirstCompositionValuations
import Gln.ArtinConjecture.GaloisFields.Assembly.HidaFamilies.FirstHypothesesPart02
import Gln.ArtinConjecture.GaloisFields.Assembly.HidaFamilies.FirstHypothesesPart03
import Gln.ArtinConjecture.GaloisFields.Assembly.HidaFamilies.FirstHypothesesPart01
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Conclusions
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.FamilyAssemblyConclusions.firstConclusionOfLocalGlobal_holds : ArtinGalois.Fam.FamilyAssemblyConclusions.FirstConclusionOfLocalGlobal := by
  unfold ArtinGalois.Fam.FamilyAssemblyConclusions.FirstConclusionOfLocalGlobal ArtinGalois.Fam.Out1
  intro hL hU hC inst up ins f0
  have f61 : OccurringPointsClosed := up.occurringPointsClosed₂
  have f62 : SimplePointLifting := up.f62
  have f63 : SimplePointEtaleOverBase := up.f63
  have hFA := ArtinGalois.Fam.FirstHypotheses.normalityComposition_holds ArtinGalois.FA.powerSeriesExtensionFlat_holds ArtinGalois.FA.conductorOfFlat_holds ArtinGalois.FA.faithfulReducedOfFlat_holds ArtinGalois.FA.charPReducedOfFlat_holds
     ArtinGalois.FA.coprimeKernelReducedOfFaithful_holds ArtinGalois.FA.heightOneReducedOfCoprimeCase_holds ArtinGalois.FA.valuativeOfFlatHeightOneReduced_holds ArtinGalois.FA.normalityOfFaithfulReduced_holds
     ArtinGalois.FA.normal_tensorProduct_holds
  have htr : TraceRationalImplication := ArtinGalois.Fam.FirstHypotheses.c_tr_holds ArtinGalois.Fam.F8_trace.n_join_holds ArtinGalois.Fam.F8_trace.existsLimitMapExtension_holds ArtinGalois.Fam.F8t_gen.n_join3_holds ArtinGalois.Fam.F8t_gen.unobstructedFieldExtensionCharZero_holds
     ArtinGalois.Fam.F8t_gen.traceAtFieldPoint_holds ArtinGalois.Fam.F8t_gen.p_Lift_holds ArtinGalois.Fam.F8t_gen.p_Desc_holds ArtinGalois.Fam.F8t_cl.n_join2_holds
     ArtinGalois.Fam.F8t_gen.unobstructedFieldExtension_holds ArtinGalois.Fam.F8t_cl.pHens_holds ArtinGalois.Fam.F8t_cl.pChar_holds ArtinGalois.Fam.F8t_cl.pLvl_holds
     ArtinGalois.Fam.F8t_cl.pLim_holds
  have h2b : N_F8_2b := ArtinGalois.Fam.FirstHypotheses.c_2b_holds ArtinGalois.Fam.F8_cen.n_join_holds ArtinGalois.Fam.F8_cen.n_Frob_holds ArtinGalois.Fam.F8c_lim.n_join_holds ArtinGalois.Fam.AvatarFiniteOrderLimit.n_fin_holds
     ArtinGalois.Fam.AvatarFiniteOrderLimit.n_cong_holds ArtinGalois.Fam.AvatarFiniteOrderLimit.pAv_holds ArtinGalois.Fam.F8c_lim.pRam_holds ArtinGalois.Fam.F8_cen.cheb_holds
     hU
  have h2c : ArtinGalois.Fam.FamilyFirstComposition.PolarizationConclusion := ArtinGalois.Fam.FirstHypotheses.c_2c_holds ArtinGalois.Fam.F8_pol.n_join2_holds ArtinGalois.Fam.F8_pol.cenConj_holds ArtinGalois.Fam.F8_pol.centralAvatarBaseChange_holds
  have h91 : FamilyBaseChangeImplication := ArtinGalois.Fam.FirstHypotheses.c_91_holds ArtinGalois.Fam.F9_one.n_join_holds ArtinGalois.Fam.F9_one.anchor_baseChange_holds ArtinGalois.Fam.F9_one.existsBaseChangeFamily_holds ArtinGalois.Fam.F9_one.pUniq_holds
     ArtinGalois.Fam.F9_one.pPow_holds
  have hrat : FamilyRationalityImplication := ArtinGalois.Fam.familyRationalityImplication_holds
  have hfam : HeckePolysInterpolateImplication := ArtinGalois.Fam.FirstHypotheses.c_fam_holds ArtinGalois.Fam.HeckePolysInterpolate.n_join2_holds ArtinGalois.Fam.HeckePolysInterpolate.dihedralSplittingFieldDatum_holds ArtinGalois.Fam.HeckePolysInterpolate.pAlg_holds ArtinGalois.Fam.HeckePointsOverArithmetic.n_join_holds
     ArtinGalois.Fam.HeckePointsOverArithmetic.pFrob_holds ArtinGalois.Fam.HeckePointsOverArithmetic.pDet_holds ArtinGalois.Fam.HeckePointsOverArithmetic.pSingle_holds ArtinGalois.Fam.HeckePolysInterpolate.coefficientRingExistsReduction_holds hrat
    
  have hval : ArtinGalois.Fam.FirstCompositionValuations.InertHeckeValuationImplication := ArtinGalois.Fam.FirstHypotheses.c_val_holds ArtinGalois.Fam.InertHeckePolyShape.n_join2_holds ArtinGalois.Fam.BlockValuations.n_join_holds ArtinGalois.Fam.ArithmeticCharacterExtension.n_join_holds ArtinGalois.Fam.ArithmeticCharacterExtension.pLoc_holds
     ArtinGalois.Fam.ArithmeticCharacterExtension.pEv_holds ArtinGalois.Fam.HeckeCoefficientField.n_join_holds ArtinGalois.Fam.GaloisReciprocityTransfer.compositumCMStructure_holds ArtinGalois.Fam.HeckeCoefficientField.heckeCharSatakeAlgebraicReduction_holds
     ArtinGalois.Fam.F8B_hk2.heckeCharTrivialOfAlmostAll_holds hC ArtinGalois.Fam.InducedDetHeckeCharacter.pLoc_holds ArtinGalois.Fam.FrobeniusPowerValuation.n_join3_holds
     ArtinGalois.Fam.FrobeniusPowerValuation.frobPow2_holds ArtinGalois.Fam.HeckeFrobeniusValues.n_join_holds ArtinGalois.Fam.HeckeFrobeniusValues.smallJ_holds ArtinGalois.Fam.HeckeFrobeniusValues.smallVal_holds
     ArtinGalois.Fam.FrobeniusPowerValuation.primesApart_holds ArtinGalois.Fam.FrobeniusPowerValuation.ordAt2_holds
  have hloc : FamilyLocalImplication := ArtinGalois.Fam.FirstHypotheses.c_loc_holds ArtinGalois.Fam.DescentLocalParameters.n_join_holds ArtinGalois.Fam.HeckeWeakInduction.heckeCharacterReduction_holds ArtinGalois.Fam.HeckeWeakInduction.spectralNormLtOneExtension_holds ArtinGalois.Fam.HeckeWeakInduction.weakInductionParameterReduction_holds
     ArtinGalois.Fam.HeckeWeakInduction.heckeWeakInductionReduction_holds ArtinGalois.Fam.LocalInductionOfCharacter.n_join_holds ArtinGalois.Fam.LocalInductionOfCharacter.wGal_holds ArtinGalois.Fam.LocalInductionOfCharacter.lDeg_holds
     ArtinGalois.Fam.EmbeddingPlaces.n_join_holds ArtinGalois.Fam.EmbeddingPlaces.embPlace_holds ArtinGalois.Fam.EmbeddingPlaces.wDense_holds ArtinGalois.Fam.InductionLocalCompatibility.inducedLocalGlobalOffPReduction_holds
     ArtinGalois.Fam.InductionLocalCompatibility.unrSplit_holds ArtinGalois.Fam.InductionLocalCompatibility.frobInv_holds hL ArtinGalois.Fam.CharacterHodgeTateWeights.n_join_holds
     ArtinGalois.Fam.CharacterHodgeTateWeights.etaSmall_holds ArtinGalois.Fam.CharacterHodgeTateWeights.complexConjInvertsXi_holds ArtinGalois.Fam.CharacterHodgeTateWeights.rotationMovesCorrectedWeights_holds
  have h101 : FamilyAxisImplication := ArtinGalois.Fam.FirstHypotheses.c_101_holds ArtinGalois.Fam.F10_one.n_join_holds ArtinGalois.Fam.F10_one.trivialCharacterAtOrigin_holds ArtinGalois.Fam.F10_one.zeta_holds
  have hcore : ArtinGalois.Fam.F10_gal.Core := ArtinGalois.Fam.AugmentationLimit.n_join_holds ArtinGalois.Fam.AugmentationLimit.radSeq_holds ArtinGalois.Fam.AugmentationLimit.dedekindIndependencePowers_holds
  have h103 := ArtinGalois.Fam.FirstHypotheses.c_103_holds ArtinGalois.Fam.F10_gal.n_join_holds ArtinGalois.Fam.F10_gal.trSeq_holds hcore ArtinGalois.Fam.F10_three.n_join_holds
     ArtinGalois.Fam.F10_three.pChain_holds ArtinGalois.Fam.F10_three.pStep_holds
  have hdesc : ArtinGalois.Fam.DescentMinimalPrime.LimitOfDescentsAboveSimpleLimit := ArtinGalois.Fam.DescendedFormExistence.n_join_holds (ArtinGalois.Fam.DescendedForm.n_join_holds ArtinGalois.Fam.DescendedForm.ordDown1_holds ArtinGalois.Fam.DescendedForm.blkDown1_holds)
  have htw : ArtinGalois.Fam.DescentMinimalPrime.PTwist := ArtinGalois.Fam.HeckeAlgebraTwist.n_join_holds (ArtinGalois.Fam.TwistedLimitPoints.n_join_holds ArtinGalois.Fam.TwistedLimitPoints.twSat_holds ArtinGalois.Fam.TwistedLimitPoints.twForm_holds)
    (ArtinGalois.Fam.TwistedPointSystem.n_join_holds ArtinGalois.Fam.TwistedPointSystem.twSys_holds ArtinGalois.Fam.TwistedPointSystem.twExact_holds)
  have h13 : ArtinGalois.Fam.FirstCompositionValuations.InductionStepOfAxisWeightMap := ArtinGalois.Fam.FirstHypotheses.c_13_holds ArtinGalois.Fam.FamilyInductionStep.n_join3_holds ArtinGalois.Fam.SubfieldDescentStep.germLift_holds ArtinGalois.Fam.SubfieldDescentStep.liesSub_holds ArtinGalois.Fam.SubfieldDescentStep.satPow_holds
     ArtinGalois.Fam.SubfieldDescentStep.gamTriv_holds ArtinGalois.Fam.DescentMinimalPrime.n_join_holds hdesc htw
     ArtinGalois.Fam.DescentMinimalPrime.oldPointSimpleIntegral_holds ArtinGalois.Fam.DescentMinimalPrime.pOpen_holds ArtinGalois.Fam.simplePointUniqueComponentImplication_holds f61
     f62 f63 ArtinGalois.Fam.limitEigensystemImplication_holds
  exact (ArtinGalois.Fam.FirstCompositionValuations.j1_holds ArtinGalois.Fam.n_ApiFake_holds ArtinGalois.Fam.recognitionImplication_holds hFA.1 ArtinGalois.FA.f_degree_holds
    ArtinGalois.Fam.ultrapowerFamilyRingProperties_holds htr ArtinGalois.Fam.scalarOperatorValueTheorem_holds ArtinGalois.Fam.blockPolynomialsStatement_holds
    ArtinGalois.Fam.F8_cen.n_Frob_holds h2b h2c
    ArtinGalois.Fam.levelIndependenceImplication_holds h91 ArtinGalois.Fam.changeOfDatumImplication_holds ArtinGalois.Fam.germAtOriginImplication_holds
    hrat ArtinGalois.Fam.baseChange_family_maps_to_axis_holds hfam hval ArtinGalois.Fam.familyAlmostEverywhereImplication_holds hloc ArtinGalois.Fam.n_F10_4_holds h101
    h103.1 h103.2
    ArtinGalois.Fam.solubleDescent_baseCase_holds h13 ArtinGalois.Fam.solubleDescent_holds) up ins f0
