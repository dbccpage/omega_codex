import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.OneModule.Main
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory Ideal
variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {r p q : ℕ} {X : Cx A} {u dL : Fin (r + 1) → A}
  {σ a₀ : Fin (r + 1)} {k : ℤ} {𝔰 𝔞 : Ideal A} {κ : Cap r → Mat X X}

theorem IsUnits.top_lift (hu : IsUnits p q u σ) (ff : IsTermwiseFiniteFree X) (h : ∀ i > k, cyc X (spanPSupIU p u) i ≤ boundary₂ X (spanPSupIU p u) i) :
    (∀ i > k, cyc X ⊥ i ≤ boundary₂ X ⊥ i) ∧ ∀ i ≥ k, ∀ 𝔟, 𝔟 = ParameterIdeal u ∨ 𝔟 = spanPSupIU p u →
      cyc X 𝔟 i ≤ cyc X ⊥ i ⊔ boundary₂ X 𝔟 i ∧ cyc X ⊥ i ⊓ boundary₂ X 𝔟 i ≤ boundary₂ X ⊥ i ⊔ 𝔟 • cyc X ⊥ i := by
  obtain ⟨f0, f1, f2⟩ := OneModule₂.fine_three hu ff h
  refine ⟨f0.ex, ?_⟩
  rintro i hi _ (rfl | rfl)
  exacts [⟨f1.surj i hi, f1.inj i hi⟩, ⟨f2.surj i hi, f2.inj i hi⟩]

theorem IsExterior.first (h : IsExterior p u κ k 𝔰 dL) (hu : IsUnits p q u σ) (ff : IsTermwiseFiniteFree X) (ne : a₀ ≠ σ) (un : IsUnit (dL a₀)) :
    ∃ 𝔞, IsTop X ⊥ k 𝔞 ∧ 𝔞 ⊔ span {(p : A), u a₀} = 𝔰 ∧
      ∀ b γ, u b - u a₀ * γ ∈ 𝔞 ⊔ span {(p : A)} → dL b - dL a₀ * γ ∈ 𝔰 := OneModule₂.first h hu ff ne un

theorem IsExterior.one (h : IsExterior p u κ k 𝔰 dL) (hu : IsUnits p q u σ) (ff : IsTermwiseFiniteFree X) (ne : a₀ ≠ σ) (un : IsUnit (dL a₀))
    (cm : IsCM (A ⧸ 𝔰)) (t : IsTop X ⊥ k 𝔞) (thin : 𝔰.minimalPrimes ⊆ (𝔞 ⊔ span {(p : A)}).minimalPrimes) :
    IsLine X ⊥ k 𝔞 ∧ IsCM (A ⧸ 𝔞) ∧ Reg 𝔞 (p : A) ∧ Ann (𝔞 ⊔ span {(p : A)}) (u σ) (u σ ^ (q - 1)) ∧
      ∀ γ, u σ - u a₀ * γ ∈ 𝔞 ⊔ span {(p : A)} →
        Ann (𝔞 ⊔ span {(p : A), u σ}) (u a₀) γ ∧ Ann (𝔞 ⊔ span {(p : A), u σ}) γ (u a₀) :=
  OneModule₂.one h hu ff ne un cm t thin

end ArtinAllFields.CyclicPatchedModules
