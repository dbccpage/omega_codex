import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.UniformizerQuotient
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.TransportToOverfield

namespace PadicSections
namespace G

section
variable {k L T : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra L T]
  (W : ValuationSubring T) (K : IntermediateField L T)

theorem symm_apply_mem_valuationSubring_iff [Normal L K] (σ : T ≃ₐ[L] T) (hσW : ∀ x ∈ K, σ x ∈ W ↔ x ∈ W) :
    ∀ x ∈ K, σ.symm x ∈ W ↔ x ∈ W := fun x hx => by
  have hy := aut_apply_mem_of_normal K σ.symm hx
  have := hσW _ hy
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem aut_eq_on_layer_of_tameCharacter_eq [FiniteDimensional L K] [IsGalois L K]
    (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W)
    (hres : ∀ w ∈ K, w ∈ W → ∃ c : k, W.valuation (w - algebraMap L T (algebraMap k L c)) < 1)
    {π : T} (hπK : π ∈ K) (hπ0 : π ≠ 0)
    (hval : ∀ y ∈ K, y ≠ 0 → ∃ j : ℤ, W.valuation y = W.valuation π ^ j)
    {N : ℕ} (hN : Nat.card (K ≃ₐ[L] K) = N) {ζN : k} (hζN : IsPrimitiveRoot ζN N)
    (hNk : (N : k) ≠ 0) (σ₁ σ₂ : T ≃ₐ[L] T) (h₁W : ∀ x ∈ K, σ₁ x ∈ W ↔ x ∈ W)
    (h₂W : ∀ x ∈ K, σ₂ x ∈ W ↔ x ∈ W) {ζ : T} (hζ : W.valuation ζ = 1)
    (h₁ : W.valuation (σ₁ π / π - ζ) < 1) (h₂ : W.valuation (σ₂ π / π - ζ) < 1) :
    ∀ x ∈ K, σ₁ x = σ₂ x := by
  set ρ : T ≃ₐ[L] T := σ₁.trans σ₂.symm
  have hρ : ∀ x, ρ x = σ₂.symm (σ₁ x) := fun x => rfl
  have h₂W' := symm_apply_mem_valuationSubring_iff W K σ₂ h₂W
  have hρW : ∀ x ∈ K, ρ x ∈ W ↔ x ∈ W := fun x hx =>
    (h₂W' _ (aut_apply_mem_of_normal K σ₁ hx)).trans (h₁W x hx)
  have hσ₂π : σ₂ π ≠ 0 := (map_ne_zero σ₂).2 hπ0
  have hq : W.valuation (σ₁ π / σ₂ π - 1) < 1 := by
    have := valuation_div_sub_one_lt_one_of_congr W hζ h₁ h₂
    rwa [div_div_div_cancel_right₀ hπ0] at this
  have hρπ : W.valuation (ρ π / π - 1) < 1 := by
    have hm : σ₁ π / σ₂ π ∈ K :=
      K.div_mem (aut_apply_mem_of_normal K σ₁ hπK) (aut_apply_mem_of_normal K σ₂ hπK)
    have := valuation_map_sub_one_lt_one W K σ₂.symm h₂W' hm hq
    rwa [map_div₀, AlgEquiv.symm_apply_apply, ← hρ] at this
  have hρπ0 : ρ π ≠ 0 := (map_ne_zero ρ).2 hπ0
  have hall : ∀ y ∈ K, y ≠ 0 → W.valuation (ρ y / y - 1) < 1 := by
    intro y hy hy0
    obtain ⟨j, hj⟩ := hval y hy hy0
    have q := valuation_aut_div_uniformizer_quotient_zpow W K hk hres ρ hρW hπK hπ0 hy hy0 hj
    have p := valuation_zpow_sub_one_lt_one₂ W hρπ j
    have r := valuation_mul_sub_one_lt_one₆ W q p
    rwa [div_mul_cancel₀ _ (zpow_ne_zero _ (div_ne_zero hρπ0 hπ0))] at r
  set τ := ρ.restrictNormal K
  have hτN : τ ^ N = 1 := by rw [← hN]; exact pow_card_eq_one'
  have hkK : ∀ c : k, algebraMap L K (algebraMap k L c) ∈ W.comap (algebraMap K T) := fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact hk c
  have hτ1 : τ = 1 := eq_one_of_valuation_div_sub_one_lt_one (W.comap (algebraMap K T)) hkK τ hτN hζN hNk (fun y hy0 => by
    rw [comap_valuation_lt_one_iff₁₆, map_sub, map_div₀, map_one, AlgEquiv.restrictNormal_commutes]
    exact hall y.1 y.2 (fun h => hy0 (Subtype.ext h)))
  intro x hx
  have := AlgEquiv.restrictNormal_commutes ρ K ⟨x, hx⟩
  rw [show ρ.restrictNormal K = τ from rfl, hτ1] at this
  change x = ρ x at this
  rw [hρ] at this
  have h3 := congrArg σ₂ this
  rw [AlgEquiv.apply_symm_apply] at h3
  exact h3.symm

end

end G
end PadicSections
