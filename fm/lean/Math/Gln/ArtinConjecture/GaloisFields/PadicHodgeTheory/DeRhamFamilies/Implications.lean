import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Hypotheses
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TwoSidedSeries.Circle
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGalois.ConditionalDeRhamCriteria
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.TateSenFontaineInputs

def ExpRank1 : Prop := @TateEulerCharacteristicDuality p _ → @TateSenCharacters p _ → @TateWeightUnique p _ → @FundamentalExactSequenceAlgebraic p _ → @ExpRank p _
def NegativeWeightExtensionOfTateSen : Prop := @TateEulerCharacteristicDuality p _ → @TateSenCharacters p _ → @TateWeightUnique p _ → @FundamentalExactSequenceAlgebraic p _ → @FontaineRegularityCharacters p _ → @DeRhamExtensionNegativeWeights p _
def PositiveWeightExtensionOfTateSen : Prop := @TateEulerCharacteristicDuality p _ → @TateSenCharacters p _ → @TateWeightUnique p _ → @FundamentalExactSequenceAlgebraic p _ → @FontaineRegularityCharacters p _ → @CrystallineExtensionPositiveWeights p _
def DeRhamCriterionOfInputs : Prop := @TateEulerCharacteristicDuality p _ → @TateSenCharacters p _ → @TateWeightUnique p _ → @FundamentalExactSequenceAlgebraic p _ → @FontaineRegularityCharacters p _ → @DeRhamSuccessiveExtCrystallineChars p _
def P82_1 : Prop := (∀ (q : ℕ) [Fact q.Prime], @TateWeightUnique q _ ∧ @FontaineRegularityCharacters q _ ∧ @FundamentalExactSequenceAlgebraic q _) → DeRhamFamilyPropositionA
def CosetHolomorphyOfTateSen : Prop := @TateEulerCharacteristicDuality p _ → @TateSenCharacters p _ → @TateWeightUnique p _ → @FamFibre p _ → @CosetHolomorphy p _
def DeRhamEveryEmbeddingOfInputs : Prop := @FundamentalExactSequenceAlgebraic p _ → @TateWeightUnique p _ → @DeRhamAtEveryEmbedding p _
def SuccessiveExtDeRhamTwistOfInputs : Prop := @TateEulerCharacteristicDuality p _ → @TateSenCharacters p _ → @SuccessiveExtDeRhamTwist p _
def NullClassKilledByDualExpOfInputs : Prop := @TateSenCharacters p _ → @FundamentalExactSequenceAlgebraic p _ → @NullClassKilledByDualExp₂ p _
def CocycleOperationOfTateSenCharacters : Prop := (∀ (q : ℕ) [Fact q.Prime], @TateSenCharacters q _ ∧ @TateWeightUnique q _ ∧ @FundamentalExactSequenceAlgebraic q _ ∧ @TateEulerCharacteristicDuality q _) → ArtinGalois.CyclotomicKernelCohomology.CocycleOperationOfCircle
end ArtinGalois.ConditionalDeRhamCriteria
