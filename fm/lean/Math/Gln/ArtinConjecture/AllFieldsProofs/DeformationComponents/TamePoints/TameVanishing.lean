import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.TameExtension
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ResiduallyTrivialRestriction.GaloisTameExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem tamePoint_tame_vanishing : ST.plainTowerTrivializesBoundedOrder (p := p) := fun 𝒦₁ h1 B => ArtinAllFieldsProofs.TameResiduallyTrivialRestriction.tame_kill 𝒦₁ h1 B

end ArtinAllFieldsProofs.CrystallinePath
