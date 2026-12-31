import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.ImplicationsFamilyFibres
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.ImplicationsTrivialSubspace
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.Statement
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TwoSidedSeries.CohomologyWithLoss
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.PadicLogarithm
set_option autoImplicit false
namespace ArtinGalois.PadicHodgeTateDualityStatements
def ExpRank1C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DeRhamStatementsOfTateInputs.ExpRank1 q _
def ExtNegWeightsOfInputsAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DeRhamStatementsOfTateInputs.NegativeWeightExtensionOfTateSen q _
def ExtPosWeightsOfInputsAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DeRhamStatementsOfTateInputs.PositiveWeightExtensionOfTateSen q _
def DeRhamSuccExtOfInputsAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DeRhamStatementsOfTateInputs.FamilyFibreDeRhamOfInputs q _
def HolomorphyOfInputsAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DeRhamStatementsOfTateInputs.Hol93m1 q _
def SuccExtTwistOfInputsAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TriangularStatementsOfTateInputs.DualExpKernelAnnihilationTriOfTate q _
def NullClassDualExpOfInputsAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TriangularStatementsOfTateInputs.NullClassKilledTriOfTateSen q _
def DeRhamEverywhereOfInputsAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TriangularStatementsOfTateInputs.ExtensionDeRhamEverywhereTriOfTate q _
def AnchoredTestStandardAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TriangularDeRhamStatements.AnchoredTestStandardTri q _
def TestKillsExpImageAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TriangularDeRhamStatements.TestKillsExpImageTri q _
def DeRhamAtBaseEmbeddingAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TriangularDeRhamStatements.ExtensionDeRhamAtBaseEmbeddingTri q _
def EveryTestStandardAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TriangularDeRhamStatements.ExtensionTestsStandardTri q _
def SuccExtTwistDualNumbersAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberDeRhamStep.SuccessiveExtTwistDualNumbers q _
def DualExpKernelDualNumbersAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberDeRhamStep.DualExpKernelNullDualNumbers q _
def CircTrC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicKernelCohomology.CircTr q _
def CircGam2C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicKernelCohomology.CircGam2 q _
def CircleH2AllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicKernelCohomology.CircH2 q _
def CircleCC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicKernelCohomology.CircleC q _
def PadicLogMulAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.PadicLogIdentityTheorem.PadicLogMulPrincipalUnits q _
def WtZeroC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.PadicLogIdentityTheorem.WtZero q _
def Kummer6C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.PadicLogIdentityTheorem.Kummer6 q _
def TateWeightUniqueAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TateSenFontaineInputs.TateWeightUnique q _
def TateSenSemilinearTwistAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist q _
def FundamentalExactSeqAlgebraicAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TateSenFontaineInputs.FundamentalExactSequenceAlgebraic q _
def FontaineRegularityCharactersAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TateSenFontaineInputs.FontaineRegularityCharacters q _
def TateEulerCharacteristicDualityAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality q _
def FamilyFibreVariantAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DeRhamExtensionStatements.FamFibreM q _
def ZeroLocusCosetIdentityAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DeRhamExtensionStatements.ZeroLocusCosetIdentity q _
def FamilyFibreDualNumbersAllPrimes₂ : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberPointsTangent.FamFibreD q _
def HolomorphyDualNumbersAllPrimes₂ : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberPointsTangent.Hol93D q _
end ArtinGalois.PadicHodgeTateDualityStatements
