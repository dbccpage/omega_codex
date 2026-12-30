import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UnramifiedQuadraticCharacters.LubinTateCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem chi_exists : ST.chi_exists (p := p) := ArtinAllFieldsProofs.LubinTateCrystallineCharacter.chi_exists p

end ArtinAllFieldsProofs.CrystallinePath
