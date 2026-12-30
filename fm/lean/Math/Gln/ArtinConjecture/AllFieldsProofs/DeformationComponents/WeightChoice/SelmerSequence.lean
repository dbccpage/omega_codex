import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.NoetherianSelection.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem subsequenceSelection : ST.subsequenceSelection (p := p) := ArtinAllFieldsProofs.NoetherianSelection.main

end ArtinAllFieldsProofs.CrystallinePath
