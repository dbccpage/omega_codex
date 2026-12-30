import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.UniversalRing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem lemma6 : ST.lemma6 (p := p) := by
  intro C 𝒦 _ h𝒦 w₀ V hV h2
  exact lemma6_cut C 𝒦 h𝒦 w₀ V hV h2

end ArtinAllFieldsProofs.CrystallinePath
