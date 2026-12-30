import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CyclotomicUnramifiedTwists.Character
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem deformationFamily_delta : ST.existsCyclotomicUnramifiedChar (p := p) := fun C 𝒦 _ _ B c hc i => ArtinAllFieldsProofs.UnramifiedCyclotomicTwist.exists_char B 𝒦 c hc (C.h i)

end ArtinAllFieldsProofs.CrystallinePath
