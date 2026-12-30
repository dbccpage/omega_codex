import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Reductions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.WeightOneTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.DeterminantTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.ClassesAndPoints

namespace AbsoluteGrothendieck.PointsSpecialisationsForms
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem w75_InC : InC p := ⟨W71.w71_Ex p, W71.etaExistsUnique_holds₂ p, W71.etaEmbeddingNaturality_holds p, W71.etaBoundByIndex_holds p, W71.discFunctionProperties_holds₃ p, W71.functionsDirectSumDecomposition_holds p,
  W71.restrictionToSigmaRingHom_holds p, W71.classesOfPoint_holds₂ p⟩
theorem gaussFieldCocycleHypotheses_holds : GaussFieldCocycleHypotheses p := ⟨GaussFieldAbelConverse.integralGeneratorDifferentBound_holds, GaussFieldAbelConverse.limitOfKummerMaps_holds₂, GaussFieldAbelConverse.etaFormProperties_holds₂, GaussFieldAbelConverse.naturality_holds, GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂, GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂, GaussFieldAbelConverse.openFixedFieldExists_holds₂,
  GaussFieldAbelConverse.derivationKernelConstants_holds₂, GaussFieldAbelConverse.tateTwistH1VanishingCp_holds₂, GaussFieldAbelConverse.Mx.isometric_embedding_extension, DeterminantFactorization.polynomialFamilyDeterminant_holds p, DeterminantFactorization.cocycleSupportDecomposition_holds p, DeterminantFactorization.integralWeightSums_holds p, DeterminantFactorization.senWeightsExist_holds₃ p, DeterminantFactorization.w64_GR p,
  DeterminantFactorization.groupRingSubstitutionRules_holds p, DeterminantFactorization.substitutionJointContinuity_holds p, DeterminantFactorization.w64_EV p, DeterminantFactorization.senWeightRules_holds p, DeterminantFactorization.integralLogarithmRules_holds p⟩
theorem abelRelationGenusZero_of_levelEtaRankOne (hR : LevelEtaRankOne p) (hW : GenusZeroWeightNorm p) : AbelRelationGenusZero p := abelRelationGenusZero_of_gaussFieldCocycle p (w75_InC p) (gaussFieldCocycleHypotheses_holds p) hR hW
theorem chowFormGenusZero_of_levelEtaRankOne (hR : LevelEtaRankOne p) (hW : GenusZeroWeightNorm p) : ChowFormGenusZero p := chowFormGenusZero_of_gaussFieldCocycle p (w75_InC p) (gaussFieldCocycleHypotheses_holds p) hR hW
theorem etaComponentsExtensionBound_holds : OldEtaComponentsExtensionBound p := etaComponentsExtensionBound_of_gaussFieldCocycle p (w75_InC p) (gaussFieldCocycleHypotheses_holds p)
theorem etaComponentsGrowthBound_of_stepProperties (hS : StepProperties p) : OldEtaComponentsGrowthBound p := etaComponentsGrowthBound_of_gaussFieldCocycle p (w75_InC p) (gaussFieldCocycleHypotheses_holds p) hS
end AbsoluteGrothendieck.PointsSpecialisationsForms
