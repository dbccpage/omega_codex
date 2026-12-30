import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DiagonalCharacters.Characters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l8chars : ST.l8chars (p := p) := by
  intro C 𝒦 _ _ Vinf I _ V₀ z₀ E _ ϖ hϖ D
  obtain ⟨ψ, hψ⟩ := ArtinAllFieldsProofs.DiagonalFamilyCharacters.l8chars_core C 𝒦 Vinf V₀ z₀ hϖ.2.2.2 D
  refine ⟨ψ, fun u => ?_⟩
  obtain ⟨hc, hp, h0, hf, hat⟩ := hψ u
  exact ⟨hc, hp, h0, hf, hat, fun i j hij => ⟨ArtinAllFieldsProofs.DiagonalFamilyCharacters.isCont_div (hc i) (hc j),
    ArtinAllFieldsProofs.DiagonalFamilyCharacters.ratio_at C 𝒦 D.e D.he (ψ u) h0 i j hij⟩⟩

end ArtinAllFieldsProofs.CrystallinePath
