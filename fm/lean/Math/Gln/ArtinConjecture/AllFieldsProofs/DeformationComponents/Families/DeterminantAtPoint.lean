import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DeterminantAtPoint.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem deformationFamily_det_at_point : ST.detAtCrystallinePoints (p := p) := fun _ _ _ h𝒦 _ _ _ _ _ _ _ _ _ hS δ hδ _ hX b hc u s =>
  ArtinAllFieldsProofs.DeterminantAtPoint.main h𝒦 hS.lift δ hδ hX b hc u s

end ArtinAllFieldsProofs.CrystallinePath
