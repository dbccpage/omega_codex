import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Defs

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.A
open Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {K Ω Γ : Type} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [TopologicalSpace Γ] (π : Γ →* Ω ≃ₐ[K] Ω) (θ : Γ → ℂ_[p])
def HasWeightAtEmbedding (ι : Ω →+* Qb p) (m : ℤ) : Prop := ∃ b ≠ (0 : ℂ_[p]), ∀ᶠ z in 𝓝 1, z ∈ MotivicMarkedExtensions.PairsOverPlace π ι → θ z.1 * b = zC p (padicCyclotomicChar z.2 ^ m : ℤ_[p]ˣ) * z.2 • b
def IsPureAtConjugates (w : ℤ) : Prop := ∀ T : Finset (RingAut Ω), ∀ U ∈ 𝓝 (1 : Γ), ∃ (g : RingAut Ω) (ι : Qb p →+* ℂ), ∃ q > (1 : ℕ), (cyclotomicCharacter Ω p g : ℤ_[p]) = q ∧ ∀ τ ∈ T, ∃ e ∈ U, (π e).toRingEquiv = τ * g * τ⁻¹ ∧ ∃ β : Qb p, θ e = β ∧ ‖ι β‖ ^ 2 = q ^ w
end
def NormToRationals : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω Γ : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group Γ] [TopologicalSpace Γ] [Pf Γ] (π : Γ →* Ω ≃ₐ[K] Ω), p ≠ 2 → Continuous π → IsOpen (π.range : Set (Ω ≃ₐ[K] Ω)) →
  ∃ (d : ℕ) (t : Fin d → Γ) (c : ℤ_[p]ˣ), ¬ IsOfFinOrder c ∧ ∀ (w : ℤ) (θ : Γ →* ℂ_[p]) (L : IntermediateField ℚ_[p] (Qb p)), Continuous θ → FiniteDimensional ℚ_[p] L → (∀ᶠ e in 𝓝 1, ∃ x ∈ L, θ e = x) → (∀ ι, ∃ m, HasWeightAtEmbedding π θ ι m) → IsPureAtConjugates π θ w →
    IsOfFinOrder ((∏ i, θ (t i)) ^ 2 * zC p (c ^ (-w) : ℤ_[p]ˣ))
end ProPGrothendieck.MonodromyTensorLemmas.A
