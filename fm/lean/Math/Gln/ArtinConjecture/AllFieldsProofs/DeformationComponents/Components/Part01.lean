import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Component
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.FrobeniusPolynomial.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem lemma4 : ST.lemma4 (p := p) := fun C w 𝒦 _ _ X ρ hX => ArtinAllFieldsProofs.BoundedPeriodFrobeniusPoly.frobPoly C w 𝒦 X ρ hX

end ArtinAllFieldsProofs.CrystallinePath
