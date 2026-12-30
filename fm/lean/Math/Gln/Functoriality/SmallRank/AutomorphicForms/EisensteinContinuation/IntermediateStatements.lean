import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Statement
open MeasureTheory Filter Topology
noncomputable section
namespace EisensteinContinuation
def StQ : Prop := ∀ (X : Type) (d : Data X), d.Facts → ∃ (m : ℕ) (q : d.ℋ → ℕ → ℂ → ℂ),
  (∀ h i, Differentiable ℂ (q h i)) ∧
  (∀ h s, ∀ w ∈ d.𝒲, ∑ i ∈ Finset.range m, q h i s • (d.R h)^[i] (d.flatSection s w) = 0 ∧
    ∑ i ∈ Finset.range m, q h i s • (d.R h)^[i] (d.flatSection (-s) w) = 0) ∧ 0 < m ∧ ∀ s₀, ∃ h, q h 0 s₀ ≠ 0
def StHol : Prop := ∀ (X : Type) (d : Data X), d.Basic → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (r : ℝ) (ℓ : (X → ℂ) → E),
  (∀ φ ∈ d.𝒞, ∀ φ' ∈ d.𝒞, ∀ B B', d.Bd r B φ → d.Bd r B' φ' → ∀ c : ℂ, ℓ (φ + c • φ') = ℓ φ + c • ℓ φ') →
  (∃ C, ∀ φ ∈ d.𝒞, ∀ B, d.Bd r B φ → ‖ℓ φ‖ ≤ C * B) →
  ∀ (S : Set ℂ) (G : ℂ → X → ℂ) (B : ℝ), IsOpen S → (∀ x, DifferentiableOn ℂ (fun s => G s x) S) →
  (∀ s ∈ S, G s ∈ d.𝒞 ∧ d.Bd r B (G s)) → DifferentiableOn ℂ (fun s => ℓ (G s)) S
def ConstantTermVanishingCriterion : Prop := ∀ (X : Type) (d : Data X), d.Facts → ∀ (s : ℂ), s.re < -d.ρ → ∀ w ∈ d.𝒲, ∀ h r χ,
  d.InWeightedL2 r χ → (∀ j ≠ d.p, d.constantTerm₂ j (d.R h χ) = 0) → d.constantTerm₂ d.p (d.R h χ) = d.flatSection s w →
  (∀ c, d.IsRapidlyDecreasingCusp c → d.ip (d.R h χ) c = 0) → d.R h χ = 0
def StEis : Prop := ∀ (X : Type) (d : Data X), d.Facts → ∀ x₁ > d.ρ, ∀ x₂ > d.ρ, ∃ r : ℝ, ∀ w ∈ d.𝒲,
  ∀ (S : Set ℂ) (b : ℂ → ℝ → ℂ), IsOpen S → (∀ t, DifferentiableOn ℂ (fun s => b s t) S) →
  (∀ s ∈ S, ∀ t, ‖b s t‖ ≤ Real.exp (x₁ * t) + Real.exp (x₂ * t)) →
  (∀ x, DifferentiableOn ℂ (fun s => d.EisensteinSum (d.mulHeightFunction (b s) w) x) S) ∧
    ∃ B, ∀ s ∈ S, d.Bd r B (d.EisensteinSum (d.mulHeightFunction (b s) w))
end EisensteinContinuation
