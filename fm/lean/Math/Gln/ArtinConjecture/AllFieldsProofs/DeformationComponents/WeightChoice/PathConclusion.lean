import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.OrdinaryPath.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem join : ST.join (p := p) := ArtinAllFieldsProofs.ResiduallyTrivialTowers.join_main

end ArtinAllFieldsProofs.CrystallinePath
