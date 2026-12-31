import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.WeightAndLatticeChoice.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem divisibleWeightExists : ST.divisibleWeightExists (p := p) := ArtinAllFieldsProofs.WeightLatticeChoice.main

end ArtinAllFieldsProofs.CrystallinePath
