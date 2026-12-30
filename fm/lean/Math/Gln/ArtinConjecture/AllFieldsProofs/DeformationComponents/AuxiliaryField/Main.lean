import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamily.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem lemma7a : ST.lemma7a (p := p) := ArtinAllFieldsProofs.FiniteAlgebraDilation.lemma7a_aux

end ArtinAllFieldsProofs.CrystallinePath
