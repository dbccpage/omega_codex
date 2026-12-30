import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Unconditional
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.FunctionsAndSplittings
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.TwistsAndAdditivity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPointComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.Main

namespace AbsoluteGrothendieck.TransportRankOne
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71
variable (p : ℕ) [Fact p.Prime]

theorem step_unconditional_atEveryPrime : StepPropertiesAtEveryPrime p := W72.stepProperties_of_inputs_atEveryPrime p (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p)
  (eigenbasisBaseChange_holds p) (classesOfPoint_holds₂_atEveryPrime p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (etaBoundByIndex_holds p)

theorem transportPreservesMultiplicity_holds₃_atEveryPrime : TransportPreservesMultiplicityAtEveryPrime p :=
  transportPreservesMultiplicity_of_atEveryPrime p (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (twistedActionsComparison_holds_atEveryPrime p) (classesOfPoint_holds₂_atEveryPrime p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p)

theorem transportsAndPairsExist_holds_atEveryPrime : TransportsAndPairsExistAtEveryPrime p := transportsAndPairsExist_of_atEveryPrime p (w71_Ex_atEveryPrime p) (gaussFieldIsometricEmbeddings_holds₂ p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (twistedActionsComparison_holds_atEveryPrime p)
  (classesOfPoint_holds₂_atEveryPrime p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p) (step_unconditional_atEveryPrime p)

theorem noUniversalUnramifiedNorm_holds₂_atEveryPrime : NoUniversalUnramifiedNormAtEveryPrime p :=
  noUniversalUnramifiedNorm_of_atEveryPrime p (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (etaBoundByIndex_holds p) (classesOfPoint_holds₂_atEveryPrime p) (etaExistsUnique_holds₂ p)

theorem levelChainCofinal_holds₆_atEveryPrime : CofinalityStatementAtEveryPrime p :=
  levelChainCofinal_of_atEveryPrime p (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (etaBoundByIndex_holds p) (classesOfPoint_holds₂_atEveryPrime p) (etaExistsUnique_holds₂ p)

theorem levelEtaRankOne_holds₄_atEveryPrime : LevelEtaRankOneAtEveryPrime p :=
  levelEtaRankOne_of_atEveryPrime p (w71_Ex_atEveryPrime p) (gaussFieldIsometricEmbeddings_holds₂ p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (etaBoundByIndex_holds p) (twistedActionsComparison_holds_atEveryPrime p) (twistedActionsDiscIdentity_holds_atEveryPrime p)
    (classesOfPoint_holds₂_atEveryPrime p) (etaExistsUnique_holds₂ p) (etaEmbeddingNaturality_holds p)
    (W72.classes_torsionTranslate_invariant_atEveryPrime p (w71_Ex_atEveryPrime p) (gaussFieldIsometricEmbeddings_holds₂ p) (restrictionToSigmaRingHom_holds p) (splittingProperty_holds p) (freeModuleSplittingOnSigma_holds_atEveryPrime p) (splittingOnTorsionTranslates_holds_atEveryPrime p) (eigenbasisBaseChange_holds p) (discFunctionProperties_holds₃ p)
      (functionsDirectSumDecomposition_holds p)) (step_unconditional_atEveryPrime p)
    (W72.kernelClassesInvariant_of_inputs_atEveryPrime p (w71_Ex_atEveryPrime p) (discFunctionProperties_holds₃ p) (functionsDirectSumDecomposition_holds p) (restrictionToSigmaRingHom_holds p) (classesOfPoint_holds₂_atEveryPrime p))

end AbsoluteGrothendieck.TransportRankOne
