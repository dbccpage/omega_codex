import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.FamilyMoments
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.Implications
set_option autoImplicit false
namespace ArtinGalois.EJ
open ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
def JMain : Prop := AutomorphicParameterComparison.Lent → LocalGlobalInputs.Lent2 → Main ∧ DeligneLocalConstants.Loc ∧ Base ∧ Ops
def SingleFormTheoremImplication : Prop := Main → DeligneLocalConstants.Loc → Base → Ops → SolubleTowers.TensorAll → InducedDatumApproximation.TemperedAtUnramifiedPlaces → FamilyMoments.WtE → TwistedNonvanishingTowers₂.TowerMembersOftenGood → TwistedNonvanishingTowers₂.InducedOftenGoodPrimeRank → TwistedNonvanishingTowers₂.GoodEnlarge' →
  InducedDatumApproximation.InducedContinuationUnderHyp → FieldTowers.A01' ∧ SingleFormBaseChange
def MainTheoremsImplication : Prop := AutomorphicParameterComparison.Lent → LocalGlobalInputs.Lent2 → Main → DeligneLocalConstants.Loc → Base → Ops → GaloisInducibilityHypothesis → TopJ.EmbeddingInAlgebraicClosure → TopX.MainTheoremsAbstractFields
def JHead : Prop := AutomorphicParameterComparison.Lent → LocalGlobalInputs.Lent2 → SolubleTowers.TensorAll → FamilyMoments.WtE → TwistedNonvanishingTowers₂.TowerMembersOftenGood → TwistedNonvanishingTowers₂.InducedOftenGoodPrimeRank → TwistedNonvanishingTowers₂.GoodEnlarge' → InducedDatumApproximation.InducedContinuationUnderHyp →
  BEnd.TheoremB0_3' → TopJ.EmbeddingInAlgebraicClosure → TopX.MainTheoremsAbstractFields
def CombinedFunctorialityInputs : Prop := AutomorphicParameterComparison.Lent ∧ LocalGlobalInputs.Lent2 ∧ SolubleTowers.TensorAll
end ArtinGalois.EJ
