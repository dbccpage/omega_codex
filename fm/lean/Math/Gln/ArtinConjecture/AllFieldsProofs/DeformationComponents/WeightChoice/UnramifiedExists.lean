import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UnramifiedQuadraticCharacters.UnramifiedCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem unr_exists : ST.unr_exists (p := p) := fun z hz => ArtinAllFieldsProofs.LubinTateCrystallineCharacter.unr_exists z hz

end ArtinAllFieldsProofs.CrystallinePath
