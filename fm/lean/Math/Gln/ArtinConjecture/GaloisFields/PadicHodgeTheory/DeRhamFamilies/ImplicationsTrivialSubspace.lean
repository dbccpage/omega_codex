import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TateCohomology
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TrivialSubspace
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGalois.TriangularStatementsOfTateInputs
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.TateSenFontaineInputs ArtinGalois.DeRhamExtensionStatements ArtinGalois.TriangularDeRhamStatements

def DualExpKernelAnnihilationTriOfTate : Prop := @TateEulerCharacteristicDuality p _ → @TateSenSemilinearTwist p _ → @DualExpKernelAnnihilationTri p _
def NullClassKilledTriOfTateSen : Prop := @TateSenSemilinearTwist p _ → @FundamentalExactSequenceAlgebraic p _ → @NullClassKilledByDualExpTri p _
def ExtensionDeRhamEverywhereTriOfTate : Prop := @FundamentalExactSequenceAlgebraic p _ → @TateWeightUnique p _ → @ExtensionDeRhamEverywhereTri p _
end ArtinGalois.TriangularStatementsOfTateInputs
