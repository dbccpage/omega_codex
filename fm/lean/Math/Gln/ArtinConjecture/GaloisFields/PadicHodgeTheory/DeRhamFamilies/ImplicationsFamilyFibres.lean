import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TateCohomology
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.FamilyFibres
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TwoSidedSeries.Circle
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGalois.DeRhamStatementsOfTateInputs
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.TateSenFontaineInputs ArtinGalois.DeRhamExtensionStatements

def ExpRank1 : Prop := @TateEulerCharacteristicDuality p _ → @TateSenSemilinearTwist p _ → @TateWeightUnique p _ → @FundamentalExactSequenceAlgebraic p _ → @ExpRank p _
def NegativeWeightExtensionOfTateSen : Prop := @TateEulerCharacteristicDuality p _ → @TateSenSemilinearTwist p _ → @TateWeightUnique p _ → @FundamentalExactSequenceAlgebraic p _ → @FontaineRegularityCharacters p _ → @DeRhamExtensionNegativeWeights p _
def PositiveWeightExtensionOfTateSen : Prop := @TateEulerCharacteristicDuality p _ → @TateSenSemilinearTwist p _ → @TateWeightUnique p _ → @FundamentalExactSequenceAlgebraic p _ → @FontaineRegularityCharacters p _ → @CrystallineExtensionPositiveWeights p _
def FamilyFibreDeRhamOfInputs : Prop := @TateEulerCharacteristicDuality p _ → @TateSenSemilinearTwist p _ → @TateWeightUnique p _ → @FundamentalExactSequenceAlgebraic p _ → @FontaineRegularityCharacters p _ → @DeRhamSuccessiveExtCrystallineChars p _
def Hol93m1 : Prop := @TateEulerCharacteristicDuality p _ → @TateSenSemilinearTwist p _ → @TateWeightUnique p _ → @FamFibreM p _ → @Hol93m p _
def DualExpKernelAnnihilationOfTate : Prop := @TateEulerCharacteristicDuality p _ → @TateSenSemilinearTwist p _ → @DualExpKernelAnnihilation p _
def NullClassKilledOfTateSen : Prop := @TateSenSemilinearTwist p _ → @FundamentalExactSequenceAlgebraic p _ → @NullClassKilledByDualExp p _
def ExtensionDeRhamEverywhereOfTate : Prop := @FundamentalExactSequenceAlgebraic p _ → @TateWeightUnique p _ → @ExtensionDeRhamEverywhere p _
def CocycleOperationOfSemilinearTateSen : Prop := (∀ (q : ℕ) [Fact q.Prime], @TateSenSemilinearTwist q _ ∧ @TateWeightUnique q _ ∧ @FundamentalExactSequenceAlgebraic q _ ∧ @TateEulerCharacteristicDuality q _) → ArtinGalois.CyclotomicKernelCohomology.CocycleOperationOfCircle
end ArtinGalois.DeRhamStatementsOfTateInputs
