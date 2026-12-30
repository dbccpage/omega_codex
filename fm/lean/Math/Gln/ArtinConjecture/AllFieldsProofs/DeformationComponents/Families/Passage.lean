import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TriangularTransfer.Trans
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem tb_pass : ST.tb_pass (p := p) := fun p2 _ _ _ _ _ hA _ _ _ _ _ _ _ _ _ h S _ _ _ _ j hj E' _ π r hr hx =>
  ArtinAllFieldsProofs.FrobeniusPeriodPassage.exists_period p2 hA h S j hj E' π r hr hx

end ArtinAllFieldsProofs.CrystallinePath
