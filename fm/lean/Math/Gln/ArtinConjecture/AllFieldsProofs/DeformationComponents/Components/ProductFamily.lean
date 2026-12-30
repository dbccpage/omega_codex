import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Component
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ProductOfFamilies.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem prodFam : ST.prodFam (p := p) := fun {_} X hX I _ => ArtinAllFieldsProofs.ProductOfFamilies.main X hX I

end ArtinAllFieldsProofs.CrystallinePath
