import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightOneTheorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.FactorizationTheorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.DeterminantTheorem
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.FunctionsAndSplittings
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.TwistsAndAdditivity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.Duality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem classesEqOnTorsionTranslates_holds_atEveryPrime : ClassesEqOnTorsionTranslatesAtEveryPrime p := W72.classes_torsionTranslate_invariant_atEveryPrime p (w71_Ex_atEveryPrime p) (gaussFieldIsometricEmbeddings_holds₂ p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p) (freeModuleSplittingOnSigma_holds_atEveryPrime p) (splittingOnTorsionTranslates_holds_atEveryPrime p)
  (eigenbasisBaseChange_holds p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p)

theorem kernelClassesInvariant_holds_atEveryPrime : KernelClassesInvariantAtEveryPrime p := W72.kernelClassesInvariant_of_inputs_atEveryPrime p (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (classesOfPoint_holds₂_atEveryPrime p)

theorem stepProperties_holds₂_atEveryPrime : StepPropertiesAtEveryPrime p := W72.stepProperties_of_inputs_atEveryPrime p (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p)
  (eigenbasisBaseChange_holds p) (classesOfPoint_holds₂_atEveryPrime p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (etaBoundByIndex_holds p)

theorem genusZero_InC_atEveryPrime : PointsSpecialisationsForms.InCAtEveryPrime p :=
  ⟨w71_Ex_atEveryPrime p, etaExistsUnique_holds₂ p, etaEmbeddingNaturality_holds p, etaBoundByIndex_holds p, discFunctionProperties_holds₃ p, functionsDirectSumDecomposition_holds p, restrictionToSigmaRingHom_holds p, classesOfPoint_holds₂_atEveryPrime p⟩

theorem genusZero_InG_atEveryPrime : PointsSpecialisationsForms.GaussFieldCocycleHypothesesAtEveryPrime p :=
  ⟨GaussFieldAbelConverse.integralGeneratorDifferentBound_holds, GaussFieldAbelConverse.limitOfKummerMaps_holds₂, GaussFieldAbelConverse.etaFormProperties_holds₂, GaussFieldAbelConverse.naturality_holds, GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂, GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂_atEveryPrime, GaussFieldAbelConverse.openFixedFieldExists_holds₂, GaussFieldAbelConverse.derivationKernelConstants_holds₂,
    GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂_atEveryPrime, GaussFieldAbelConverse.Mx.isometric_embedding_extension, DeterminantFactorization.polynomialFamilyDeterminant_holds_atEveryPrime p, DeterminantFactorization.cocycleSupportDecomposition_holds_atEveryPrime p, DeterminantFactorization.integralWeightSums_holds p, DeterminantFactorization.senWeightsExist_holds₃_atEveryPrime p, DeterminantFactorization.w64_GR p,
    DeterminantFactorization.groupRingSubstitutionRules_holds p, DeterminantFactorization.substitutionJointContinuity_holds p, DeterminantFactorization.w64_EV_atEveryPrime p, DeterminantFactorization.senWeightRules_holds_atEveryPrime p, DeterminantFactorization.integralLogarithmRules_holds_atEveryPrime p⟩

structure PartsAtEveryPrime : Prop where
  nc : ConstantClassPlane.NoConstantClassOfStepAtEveryPrime p
  tr : GenusZeroDataExistAtEveryPrime p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → SenOperatorChangeOfSectionAtEveryPrime p → ClassesOfPointAtEveryPrime p → EtaExistsUnique p → EtaEmbeddingNaturality p → TransportPreservesMultiplicityAtEveryPrime p
  pair : GenusZeroDataExistAtEveryPrime p → EmbeddingStatement p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → SenOperatorChangeOfSectionAtEveryPrime p → ClassesOfPointAtEveryPrime p → EtaExistsUnique p → EtaEmbeddingNaturality p →
    StepPropertiesAtEveryPrime p → TransportsAndPairsExistAtEveryPrime p
  cof : GenusZeroDataExistAtEveryPrime p → FunAuxiliaryStatement p → IndependenceStatement p → RestrictionToSigmaRingHom p → EtaBoundByIndex p → ClassesOfPointAtEveryPrime p → EtaExistsUnique p → CofinalityStatementAtEveryPrime p
  r1 : GenusZeroDataExistAtEveryPrime p → EmbeddingStatement p → FunAuxiliaryStatement p → IndependenceStatement p → RestrictionToSigmaRingHom p → EtaBoundByIndex p → SenOperatorChangeOfSectionAtEveryPrime p → TwistedActionsDiscIdentityAtEveryPrime p →
    ClassesOfPointAtEveryPrime p → EtaExistsUnique p → EtaEmbeddingNaturality p → ClassesEqOnTorsionTranslatesAtEveryPrime p → StepPropertiesAtEveryPrime p → KernelClassesInvariantAtEveryPrime p → LevelEtaRankOneAtEveryPrime p
  ab : PointsSpecialisationsForms.InCAtEveryPrime p → PointsSpecialisationsForms.GaussFieldCocycleHypothesesAtEveryPrime p → LevelEtaRankOneAtEveryPrime p → PointsSpecialisationsForms.GenusZeroWeightNormAtEveryPrime p → AbelRelationGenusZeroAtEveryPrime p
  chow : PointsSpecialisationsForms.InCAtEveryPrime p → PointsSpecialisationsForms.GaussFieldCocycleHypothesesAtEveryPrime p → LevelEtaRankOneAtEveryPrime p → PointsSpecialisationsForms.GenusZeroWeightNormAtEveryPrime p → ChowFormGenusZeroAtEveryPrime p
  x2 : PointsSpecialisationsForms.InCAtEveryPrime p → PointsSpecialisationsForms.GaussFieldCocycleHypothesesAtEveryPrime p → OldEtaComponentsExtensionBound p
  hi : PointsSpecialisationsForms.InCAtEveryPrime p → PointsSpecialisationsForms.GaussFieldCocycleHypothesesAtEveryPrime p → StepPropertiesAtEveryPrime p → OldEtaComponentsGrowthBoundAtEveryPrime p
  ch : PointsSpecialisationsForms.ChowFormExistence p
  hw : CrossedProductTowers.GenusZeroCuspWeightNormAtEveryPrime p
  pl : CrossedProductTowers.ChowFormExists p → CrossedProductTowers.PencilGaussBound p
  link : CrossedProductTowers.ChowFormSupportEq p
  pts : CrossedProductTowers.ChowFormHyperplanePoints p
  dim : CrossedProductTowers.ChowFormSupportDimLeOne p
  gen : CrossedProductTowers.GenericPointStatement₅ p
  cpt : CrossedProductTowers.BoundedFamilyUltralimitExists p
  lim : CrossedProductTowers.LimitProperties p
  gal : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p
  om : CrossedProductTowers.DifferentialOfCharacterAtEveryPrime p
  lam : CrossedProductTowers.GaussPointLambdaExistsAtEveryPrime p
  cap : CrossedProductTowers.QuotientByCuspInertiaAtEveryPrime p
  bas : CrossedProductTowers.BasicStatementAtEveryPrime p
  pnt : CrossedProductTowers.Pnt_Cut_atEveryPrime p
  cuspCondition₂ : CrossedProductTowers.Cus_Cut_atEveryPrime p
  conj : CrossedProductTowers.ConjugationStatementAtEveryPrime p
  e83 : CrossedProductTowers.ExistsFullTowerAtEveryPrime p
  e91 : CrossedProductTowers.CofinalFunctionFieldAtEveryPrime p
  e92 : CrossedProductTowers.TowerGenusZeroAtEveryPrime p
  red : CrossedProductTowers.ReductionStatementAtEveryPrime p
  tow : W77.InAtEveryPrime p → TowerFormsPoints.VisibleFormCombinationOfTowerFormsAtEveryPrime p
  perf : TowerFormsPoints.InAtEveryPrime p → TowerFormsPoints.PerfectnessStatementAtEveryPrime p
  rank : TowerFormsPoints.InAtEveryPrime p → TowerFormsPoints.RankFormulaAtEveryPrime p
  tw : TowerFormsPoints.InAtEveryPrime p → TowerFormsPoints.TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p
  finL : TowerFormsPoints.InAtEveryPrime p → TowerFormsPoints.FiniteSetInFiniteExtension p
  top : TowerFormsPoints.GenusZeroSplitTheoremOfTowersAtEveryPrime p
variable {p}

namespace PartsAtEveryPrime
open AbsoluteGrothendieck.L0.Parts
variable (h : PartsAtEveryPrime p)
include h

theorem familyContainsLevel_holds : FamilyContainsLevelAtEveryPrime p := h.nc ⟨leafExists_holds₂ p, w71_Ex_atEveryPrime p, gaussFieldIsometricEmbeddings_holds₂ p, leafBaseOverGaussField_holds₂_atEveryPrime p, etaEmbeddingNaturality_holds p, discFunctionProperties_holds₃ p, functionsDirectSumDecomposition_holds p,
  thetaEigenvalueOnJets_holds_atEveryPrime p, eigenbasisBaseChange_holds p, classesOfPoint_holds₂_atEveryPrime p, classDuality_holds₂_atEveryPrime p, dualityThetaCompatibility_holds₄_atEveryPrime p⟩ (stepProperties_holds₂_atEveryPrime p)

theorem transportPreservesMultiplicity_holds : TransportPreservesMultiplicityAtEveryPrime p :=
  h.tr (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (twistedActionsComparison_holds_atEveryPrime p) (classesOfPoint_holds₂_atEveryPrime p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p)

theorem transportsAndPairsExist_holds₂ : TransportsAndPairsExistAtEveryPrime p := h.pair (w71_Ex_atEveryPrime p) (gaussFieldIsometricEmbeddings_holds₂ p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (twistedActionsComparison_holds_atEveryPrime p) (classesOfPoint_holds₂_atEveryPrime p)
  (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (stepProperties_holds₂_atEveryPrime p)

theorem levelChainCofinal_holds : CofinalityStatementAtEveryPrime p :=
  h.cof (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (etaBoundByIndex_holds p) (classesOfPoint_holds₂_atEveryPrime p) (etaExistsUnique_holds₂ p)

theorem levelEtaRankOne_holds : LevelEtaRankOneAtEveryPrime p := h.r1 (w71_Ex_atEveryPrime p) (gaussFieldIsometricEmbeddings_holds₂ p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (etaBoundByIndex_holds p)
  (twistedActionsComparison_holds_atEveryPrime p) (twistedActionsDiscIdentity_holds_atEveryPrime p) (classesOfPoint_holds₂_atEveryPrime p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (classesEqOnTorsionTranslates_holds_atEveryPrime p) (stepProperties_holds₂_atEveryPrime p) (kernelClassesInvariant_holds_atEveryPrime p)

theorem stepsExist_holds : StepsExistAtEveryPrime p := W72.stepsExist_of_transports_atEveryPrime p (w71_Ex_atEveryPrime p) (gaussFieldIsometricEmbeddings_holds₂ p) h.transportsAndPairsExist_holds₂

theorem abelRelationGenusZero_holds : AbelRelationGenusZeroAtEveryPrime p := h.ab (genusZero_InC_atEveryPrime p) (genusZero_InG_atEveryPrime p) h.levelEtaRankOne_holds h.hw

theorem towerFormsPoints_hypotheses_hold : TowerFormsPoints.InAtEveryPrime p :=
  ⟨w71_Ex_atEveryPrime p, etaExistsUnique_holds₂ p, discFunctionProperties_holds₃ p, classesOfPoint_holds₂_atEveryPrime p, sectionGivesBlock_holds_atEveryPrime p, rankAdditivity_holds_atEveryPrime p, h.stepsExist_holds, stepProperties_holds₂_atEveryPrime p, h.familyContainsLevel_holds, h.levelEtaRankOne_holds, h.abelRelationGenusZero_holds,
    GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂_atEveryPrime, GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂, GaussFieldAbelConverse.derivationKernelConstants_holds₂, DeterminantFactorization.surfaceSubgroupFirstProperty_holds p, h.gal, h.om, h.lam, h.cap, h.bas, GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂_atEveryPrime,
    SenSplittingMarkedGroup.galoisDataGivesSenOperator_holds_atEveryPrime, h.pnt, h.cuspCondition₂, h.conj⟩

theorem towerOfLevels_hypotheses_hold : W77.InAtEveryPrime p :=
  ⟨w71_Ex_atEveryPrime p, gaussFieldIsometricEmbeddings_holds₂ p, etaExistsUnique_holds₂ p, etaEmbeddingNaturality_holds p, etaBoundByIndex_holds p, classesOfPoint_holds₂_atEveryPrime p, h.stepsExist_holds, stepProperties_holds₂_atEveryPrime p, h.familyContainsLevel_holds, h.transportPreservesMultiplicity_holds,
    h.transportsAndPairsExist_holds₂, h.levelChainCofinal_holds, h.levelEtaRankOne_holds, h.abelRelationGenusZero_holds, h.chow (genusZero_InC_atEveryPrime p) (genusZero_InG_atEveryPrime p) h.levelEtaRankOne_holds h.hw,
    h.hi (genusZero_InC_atEveryPrime p) (genusZero_InG_atEveryPrime p) (stepProperties_holds₂_atEveryPrime p), h.x2 (genusZero_InC_atEveryPrime p) (genusZero_InG_atEveryPrime p), DeterminantFactorization.surfaceSubgroupFirstProperty_holds p, DeterminantFactorization.weightOneHomWithCusps_holds_atEveryPrime p, DeterminantFactorization.weightOneFixedVector_holds_atEveryPrime p,
    h.pl h.ch, h.link, h.pts, h.dim, h.gen, h.cpt, h.lim, h.gal, h.om, h.pnt, h.cuspCondition₂, h.perf h.towerFormsPoints_hypotheses_hold,
    h.rank h.towerFormsPoints_hypotheses_hold, h.tw h.towerFormsPoints_hypotheses_hold, fun n G S hS => by
      obtain ⟨L, x0, F, hL, D, h1, h2, -, h3⟩ := h.finL h.towerFormsPoints_hypotheses_hold n G S hS
      exact ⟨L, x0, F, hL, D, h1, h2, h3⟩⟩

end PartsAtEveryPrime

end AbsoluteGrothendieck.L0
