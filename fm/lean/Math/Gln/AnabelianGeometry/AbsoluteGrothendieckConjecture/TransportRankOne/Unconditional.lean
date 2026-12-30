import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.Duality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.ClassesOnSublattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointExistence

namespace AbsoluteGrothendieck.TransportRankOne
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem step_unconditional : StepProperties p := W72.stepProperties_of_inputs p (w71_Ex p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p)
  (eigenbasisBaseChange_holds p) (classesOfPoint_holds₂ p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (etaBoundByIndex_holds p)
theorem transportPreservesMultiplicity_holds₃ : TransportPreservesMultiplicity p :=
  transportPreservesMultiplicity_of p (w71_Ex p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (twistedActionsComparison_holds p) (classesOfPoint_holds₂ p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p)
theorem transportsAndPairsExist_holds : TransportsAndPairsExist p := transportsAndPairsExist_of p (w71_Ex p) (gaussFieldIsometricEmbeddings_holds₂ p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (twistedActionsComparison_holds p)
  (classesOfPoint_holds₂ p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (step_unconditional p)
theorem noUniversalUnramifiedNorm_holds₂ : NoUniversalUnramifiedNorm p :=
  noUniversalUnramifiedNorm_of p (w71_Ex p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (etaBoundByIndex_holds p) (classesOfPoint_holds₂ p) (etaExistsUnique_holds₂ p)
theorem levelChainCofinal_holds₆ : CofinalityStatement p :=
  levelChainCofinal_of p (w71_Ex p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (etaBoundByIndex_holds p) (classesOfPoint_holds₂ p) (etaExistsUnique_holds₂ p)
theorem levelEtaRankOne_holds₄ : LevelEtaRankOne p :=
  levelEtaRankOne_of p (w71_Ex p) (gaussFieldIsometricEmbeddings_holds₂ p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (etaBoundByIndex_holds p) (twistedActionsComparison_holds p) (twistedActionsDiscIdentity_holds p)
    (classesOfPoint_holds₂ p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p)
    (W72.classes_torsionTranslate_invariant p (w71_Ex p) (gaussFieldIsometricEmbeddings_holds₂ p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p) (freeModuleSplittingOnSigma_holds p) (splittingOnTorsionTranslates_holds p) (eigenbasisBaseChange_holds p) (discFunctionProperties_holds₃ p)
      (functionsDirectSumDecomposition_holds p)) (step_unconditional p)
    (W72.kernelClassesInvariant_of_inputs p (w71_Ex p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (classesOfPoint_holds₂ p))

end AbsoluteGrothendieck.TransportRankOne
