import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.RootsWellDefined.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l5_roots : ST.frobeniusRootsUniqueUpToOrder (p := p) := ArtinAllFieldsProofs.RepresentationRootsUnique.main

end ArtinAllFieldsProofs.CrystallinePath
