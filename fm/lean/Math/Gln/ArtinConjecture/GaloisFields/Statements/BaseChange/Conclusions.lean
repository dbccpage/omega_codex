import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Implications
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.CyclicMultiplicity
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.UnramifiedComparison
set_option autoImplicit false
namespace ArtinGalois.InductionBaseChangeConclusions
open ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
def BaseChangeAuxiliaryFacts : Prop := Main ∧ DeligneLocalConstants.Loc ∧ Base ∧ Ops ∧ FunGam ∧ FunSum ∧ ParameterEqOfGammaFactorEq ∧ WeakInductionBaseChangeTransfer ∧ BrauerD ∧ MackeyF ∧ L2c ∧ L1c ∧ InducedFamilyCharacter.IndTr ∧
  AbelianExtensionCharacters.StepChars ∧ AbelianExtensionCharacters.Conj ∧ InducedDatumApproximation.TemperedAtUnramifiedPlaces ∧ TwistedNonvanishingTowers₂.SumWeakBaseChangeLemma
def AuxiliaryFactsOfAutomorphicInputs : Prop := AutomorphicParameterComparison.Lent → LocalGlobalInputs.Lent2 → AutomorphicAnalyticInputs.Tree → BaseChangeAuxiliaryFacts
def MainTheoremsOfInducibility : Prop := AutomorphicParameterComparison.Lent → LocalGlobalInputs.Lent2 → TopJ.EmbeddingInAlgebraicClosure → GaloisInducibilityHypothesis → TopX.MainTheoremsAbstractFields
def SingleFormTheoremOfInputs : Prop := AutomorphicParameterComparison.Lent → LocalGlobalInputs.Lent2 → SolubleTowers.TensorAll → FamilyMoments.WtE → TwistedNonvanishingTowers₂.TowerMembersOftenGood → TwistedNonvanishingTowers₂.InducedOftenGoodPrimeRank → TwistedNonvanishingTowers₂.GoodEnlarge' → InducedDatumApproximation.InducedContinuationUnderHyp →
  FieldTowers.A01' ∧ SingleFormBaseChange
def JHead : Prop := AutomorphicParameterComparison.Lent → LocalGlobalInputs.Lent2 → SolubleTowers.TensorAll → FamilyMoments.WtE → TwistedNonvanishingTowers₂.TowerMembersOftenGood → TwistedNonvanishingTowers₂.InducedOftenGoodPrimeRank → TwistedNonvanishingTowers₂.GoodEnlarge' → InducedDatumApproximation.InducedContinuationUnderHyp →
  BEnd.TheoremB0_3' → TopJ.EmbeddingInAlgebraicClosure → TopX.MainTheoremsAbstractFields ∧ SingleFormBaseChange
end ArtinGalois.InductionBaseChangeConclusions
