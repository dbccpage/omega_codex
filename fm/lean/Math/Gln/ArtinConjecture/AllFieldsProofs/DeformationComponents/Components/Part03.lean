import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Part01
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Slope
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.NearbyPoints
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Trace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem lemma5b : ST.lemma5b (p := p) := by
  intro C w 𝒦 _ h𝒦 E X ρ hX hVa c hc
  obtain ⟨Q, n, hQ, -⟩ := lemma4 C w 𝒦 X ρ hX
  obtain ⟨E', a, β, hfd', hK0, hres, ha, haN, hai, hβ, i₀, hc₀, hsum⟩ := l5b_slope C w 𝒦 h𝒦 c hc
  have := hfd'
  have hfdE : FiniteDimensional ℚ_[p] E := X.fd
  obtain ⟨x₀, ⟨L, hL, hxL⟩, hRx⟩ := hVa E' a hfd' hK0 hres ha haN hai β hβ
  have := hL.2.1
  obtain ⟨ε, hε, hnear⟩ := l5b_trace C 𝒦 w X ρ Q n hQ x₀ _ i₀ c hRx hc₀ hsum
  have hd := l5b_near X x₀ L inferInstance hxL ε hε
  exact fun t ht => hd t fun y hy => ht y (hnear y hy)

end ArtinAllFieldsProofs.CrystallinePath
