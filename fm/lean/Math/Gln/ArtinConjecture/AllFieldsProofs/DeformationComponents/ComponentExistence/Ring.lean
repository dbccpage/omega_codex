import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineLiftingRing.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem componentExistence_ring : ST.kisinRingSmoothGenericFibre (p := p) := ArtinAllFieldsProofs.CrystallineLiftingRing.main

end ArtinAllFieldsProofs.CrystallinePath
