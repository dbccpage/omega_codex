import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.PointResidueFieldsTbfactor.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem deformationFamily_factor : ST.finiteLocalPointFactorization (p := p) := ArtinAllFieldsProofs.EfLpEfLpTbfactor.main

end ArtinAllFieldsProofs.CrystallinePath
