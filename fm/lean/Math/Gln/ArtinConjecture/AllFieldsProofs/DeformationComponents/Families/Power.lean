import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterPowerFamily.Power
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem deformationFamily_pow : ST.existsProPCharPower (p := p) := fun C 𝒦 _ _ _ hE B w hw => ArtinAllFieldsProofs.UnramifiedQuadraticLogarithm.exists_pow C 𝒦 B w hw hE

end ArtinAllFieldsProofs.CrystallinePath
