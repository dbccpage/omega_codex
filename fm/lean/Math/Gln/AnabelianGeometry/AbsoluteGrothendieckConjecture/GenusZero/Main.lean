import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.Duality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.ClassesOnSublattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.HyperplaneSectionStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightOneTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.DeterminantTheorem

namespace AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem classesEqOnTorsionTranslates_holds : ClassesEqOnTorsionTranslates p := W72.classes_torsionTranslate_invariant p (w71_Ex p) (gaussFieldIsometricEmbeddings_holds₂ p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p) (freeModuleSplittingOnSigma_holds p) (splittingOnTorsionTranslates_holds p)
  (eigenbasisBaseChange_holds p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p)
theorem kernelClassesInvariant_holds : KernelClassesInvariant p := W72.kernelClassesInvariant_of_inputs p (w71_Ex p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (classesOfPoint_holds₂ p)
theorem stepProperties_holds₂ : StepProperties p := W72.stepProperties_of_inputs p (w71_Ex p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p)
  (eigenbasisBaseChange_holds p) (classesOfPoint_holds₂ p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (etaBoundByIndex_holds p)
theorem genusZero_InC : PointsSpecialisationsForms.InC p :=
  ⟨w71_Ex p, etaExistsUnique_holds₂ p, etaEmbeddingNaturality_holds p, etaBoundByIndex_holds p, discFunctionProperties_holds₃ p, functionsDirectSumDecomposition_holds p, restrictionToSigmaRingHom_holds p, classesOfPoint_holds₂ p⟩
theorem genusZero_InG : PointsSpecialisationsForms.GaussFieldCocycleHypotheses p :=
  ⟨GaussFieldAbelConverse.integralGeneratorDifferentBound_holds, GaussFieldAbelConverse.limitOfKummerMaps_holds₂, GaussFieldAbelConverse.etaFormProperties_holds₂, GaussFieldAbelConverse.naturality_holds, GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂, GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂, GaussFieldAbelConverse.openFixedFieldExists_holds₂, GaussFieldAbelConverse.derivationKernelConstants_holds₂,
    GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂, GaussFieldAbelConverse.Mx.isometric_embedding_extension, DeterminantFactorization.polynomialFamilyDeterminant_holds p, DeterminantFactorization.cocycleSupportDecomposition_holds p, DeterminantFactorization.integralWeightSums_holds p, DeterminantFactorization.senWeightsExist_holds₃ p, DeterminantFactorization.w64_GR p,
    DeterminantFactorization.groupRingSubstitutionRules_holds p, DeterminantFactorization.substitutionJointContinuity_holds p, DeterminantFactorization.w64_EV p, DeterminantFactorization.senWeightRules_holds p, DeterminantFactorization.integralLogarithmRules_holds p⟩

structure Parts : Prop where
  nc : ConstantClassPlane.NoConstantClassOfStep p
  tr : GenusZeroDataExist p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → SecAuxiliaryStatement p → ClassesOfPoint p → EtaExistsUnique p → EtaEmbeddingNaturality p → TransportPreservesMultiplicity p
  pair : GenusZeroDataExist p → EmbeddingStatement p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → SecAuxiliaryStatement p → ClassesOfPoint p → EtaExistsUnique p → EtaEmbeddingNaturality p →
    StepProperties p → TransportsAndPairsExist p
  cof : GenusZeroDataExist p → FunAuxiliaryStatement p → IndependenceStatement p → RestrictionToSigmaRingHom p → EtaBoundByIndex p → ClassesOfPoint p → EtaExistsUnique p → CofinalityStatement p
  r1 : GenusZeroDataExist p → EmbeddingStatement p → FunAuxiliaryStatement p → IndependenceStatement p → RestrictionToSigmaRingHom p → EtaBoundByIndex p → SecAuxiliaryStatement p → TwistedActionsDiscIdentity p →
    ClassesOfPoint p → EtaExistsUnique p → EtaEmbeddingNaturality p → ClassesEqOnTorsionTranslates p → StepProperties p → KernelClassesInvariant p → LevelEtaRankOne p
  ab : PointsSpecialisationsForms.InC p → PointsSpecialisationsForms.GaussFieldCocycleHypotheses p → LevelEtaRankOne p → PointsSpecialisationsForms.GenusZeroWeightNorm p → AbelRelationGenusZero p
  chow : PointsSpecialisationsForms.InC p → PointsSpecialisationsForms.GaussFieldCocycleHypotheses p → LevelEtaRankOne p → PointsSpecialisationsForms.GenusZeroWeightNorm p → ChowFormGenusZero p
  x2 : PointsSpecialisationsForms.InC p → PointsSpecialisationsForms.GaussFieldCocycleHypotheses p → OldEtaComponentsExtensionBound p
  hi : PointsSpecialisationsForms.InC p → PointsSpecialisationsForms.GaussFieldCocycleHypotheses p → StepProperties p → OldEtaComponentsGrowthBound p
  ch : PointsSpecialisationsForms.ChowFormExistence p
  hw : CrossedProductTowers.GenusZeroCuspWeightNorm p
  pl : CrossedProductTowers.ChowFormExists p → CrossedProductTowers.PencilGaussBound p
  link : CrossedProductTowers.ChowFormSupportEq p
  pts : CrossedProductTowers.ChowFormHyperplanePoints p
  dim : CrossedProductTowers.ChowFormSupportDimLeOne p
  gen : CrossedProductTowers.GenericPointStatement₅ p
  cpt : CrossedProductTowers.BoundedFamilyUltralimitExists p
  lim : CrossedProductTowers.LimitProperties p
  gal : CrossedProductTowers.GaloisTheoryStatement p
  om : CrossedProductTowers.DifferentialOfCharacter p
  lam : CrossedProductTowers.GaussPointLambdaExists p
  cap : CrossedProductTowers.QuotientByCuspInertia p
  bas : CrossedProductTowers.BasicStatement p
  pnt : CrossedProductTowers.Pnt_Cut p
  cuspCondition₂ : CrossedProductTowers.Cus_Cut p
  conj : CrossedProductTowers.ConjugationStatement p
  e83 : CrossedProductTowers.ExistsFullTower p
  e91 : CrossedProductTowers.CofinalFunctionField p
  e92 : CrossedProductTowers.TowerGenusZero p
  red : CrossedProductTowers.ReductionStatement p
  tow : W77.In p → TowerFormsPoints.VisibleFormCombinationOfTowerForms p
  perf : TowerFormsPoints.In p → TowerFormsPoints.PerfectnessStatement p
  rank : TowerFormsPoints.In p → TowerFormsPoints.RankFormula p
  tw : TowerFormsPoints.In p → TowerFormsPoints.TwistedConjugationAction p
  finL : TowerFormsPoints.In p → TowerFormsPoints.FiniteSetInFiniteExtension p
  top : TowerFormsPoints.GenusZeroSplitTheoremOfTowers p

variable {p}
namespace Parts
variable (h : Parts p)
include h

theorem familyContainsLevel_holds : FamilyContainsLevel p := h.nc ⟨leafExists_holds₂ p, w71_Ex p, gaussFieldIsometricEmbeddings_holds₂ p, leafBaseOverGaussField_holds₂ p, etaEmbeddingNaturality_holds p, discFunctionProperties_holds₃ p, functionsDirectSumDecomposition_holds p,
  thetaEigenvalueOnJets_holds p, eigenbasisBaseChange_holds p, classesOfPoint_holds₂ p, classDuality_holds₂ p, dualityThetaCompatibility_holds₄ p⟩ (stepProperties_holds₂ p)
theorem transportPreservesMultiplicity_holds : TransportPreservesMultiplicity p :=
  h.tr (w71_Ex p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (twistedActionsComparison_holds p) (classesOfPoint_holds₂ p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p)
theorem transportsAndPairsExist_holds₂ : TransportsAndPairsExist p := h.pair (w71_Ex p) (gaussFieldIsometricEmbeddings_holds₂ p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (twistedActionsComparison_holds p) (classesOfPoint_holds₂ p)
  (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (stepProperties_holds₂ p)
theorem levelChainCofinal_holds : CofinalityStatement p :=
  h.cof (w71_Ex p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (etaBoundByIndex_holds p) (classesOfPoint_holds₂ p) (etaExistsUnique_holds₂ p)
theorem levelEtaRankOne_holds : LevelEtaRankOne p := h.r1 (w71_Ex p) (gaussFieldIsometricEmbeddings_holds₂ p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (etaBoundByIndex_holds p)
  (twistedActionsComparison_holds p) (twistedActionsDiscIdentity_holds p) (classesOfPoint_holds₂ p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (classesEqOnTorsionTranslates_holds p) (stepProperties_holds₂ p) (kernelClassesInvariant_holds p)
theorem stepsExist_holds : StepsExist p := W72.stepsExist_of_transports p (w71_Ex p) (gaussFieldIsometricEmbeddings_holds₂ p) h.transportsAndPairsExist_holds₂
theorem abelRelationGenusZero_holds : AbelRelationGenusZero p := h.ab (genusZero_InC p) (genusZero_InG p) h.levelEtaRankOne_holds h.hw

theorem towerFormsPoints_hypotheses_hold : TowerFormsPoints.In p :=
  ⟨w71_Ex p, etaExistsUnique_holds₂ p, discFunctionProperties_holds₃ p, classesOfPoint_holds₂ p, sectionGivesBlock_holds p, rankAdditivity_holds p, h.stepsExist_holds, stepProperties_holds₂ p, h.familyContainsLevel_holds, h.levelEtaRankOne_holds, h.abelRelationGenusZero_holds,
    GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂, GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂, GaussFieldAbelConverse.derivationKernelConstants_holds₂, DeterminantFactorization.surfaceSubgroupFirstProperty_holds p, h.gal, h.om, h.lam, h.cap, h.bas, GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂,
    SenSplittingMarkedGroup.galoisDataGivesSenOperator_holds, h.pnt, h.cuspCondition₂, h.conj⟩

theorem towerOfLevels_hypotheses_hold : W77.In p :=
  ⟨w71_Ex p, gaussFieldIsometricEmbeddings_holds₂ p, etaExistsUnique_holds₂ p, etaEmbeddingNaturality_holds p, etaBoundByIndex_holds p, classesOfPoint_holds₂ p, h.stepsExist_holds, stepProperties_holds₂ p, h.familyContainsLevel_holds, h.transportPreservesMultiplicity_holds,
    h.transportsAndPairsExist_holds₂, h.levelChainCofinal_holds, h.levelEtaRankOne_holds, h.abelRelationGenusZero_holds, h.chow (genusZero_InC p) (genusZero_InG p) h.levelEtaRankOne_holds h.hw,
    h.hi (genusZero_InC p) (genusZero_InG p) (stepProperties_holds₂ p), h.x2 (genusZero_InC p) (genusZero_InG p), DeterminantFactorization.surfaceSubgroupFirstProperty_holds p, DeterminantFactorization.weightOneHomWithCusps_holds p, DeterminantFactorization.weightOneFixedVector_holds p,
    h.pl h.ch, h.link, h.pts, h.dim, h.gen, h.cpt, h.lim, h.gal, h.om, h.pnt, h.cuspCondition₂, h.perf h.towerFormsPoints_hypotheses_hold,
    h.rank h.towerFormsPoints_hypotheses_hold, h.tw h.towerFormsPoints_hypotheses_hold, fun n G S hS => by
      obtain ⟨L, x0, F, hL, D, h1, h2, -, h3⟩ := h.finL h.towerFormsPoints_hypotheses_hold n G S hS
      exact ⟨L, x0, F, hL, D, h1, h2, h3⟩⟩

theorem genusZeroLocalTheoremSplit_holds : GenusZeroLocalTheoremSplit p := h.top h.towerFormsPoints_hypotheses_hold (h.tow h.towerOfLevels_hypotheses_hold) h.e83 h.e91 h.e92 h.red

end Parts
end AbsoluteGrothendieck.L0
