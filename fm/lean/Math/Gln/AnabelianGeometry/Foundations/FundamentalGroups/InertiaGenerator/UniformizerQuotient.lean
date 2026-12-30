import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.UnitsAndResidues

namespace PadicSections
namespace G

section
variable {k L T : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra L T]
  (W : ValuationSubring T) (K : IntermediateField L T)

theorem aut_apply_mem_of_normal [Normal L K] (σ : T ≃ₐ[L] T) {x : T} (hx : x ∈ K) : σ x ∈ K := by
  have := AlgEquiv.restrictNormal_commutes σ K ⟨x, hx⟩
  rw [show σ x = σ (algebraMap K T ⟨x, hx⟩) from rfl, ← this]
  exact (σ.restrictNormal K ⟨x, hx⟩).2

theorem valueGroup_pow_left_injective {a b : W.ValueGroup} {e : ℕ} (he : e ≠ 0) (h : a ^ e = b ^ e) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd h (pow_lt_pow_left₀ hab zero_le he).ne
  · exact hab
  · exact absurd h (pow_lt_pow_left₀ hab zero_le he).ne'

theorem valuation_map_uniformizer_eq (σ : T ≃ₐ[L] T) (hσW : ∀ x ∈ K, σ x ∈ W ↔ x ∈ W) {π : T} (hπK : π ∈ K)
    (hπ0 : π ≠ 0) {e : ℕ} {t : L} (hte : W.valuation (algebraMap L T t) = W.valuation π ^ e)
    (ht1 : W.valuation (algebraMap L T t) < 1) : W.valuation (σ π) = W.valuation π := by
  have hvπ : W.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
  have ht0 : algebraMap L T t ≠ 0 := by
    intro h; rw [h, map_zero] at hte; exact pow_ne_zero _ hvπ hte.symm
  have he : e ≠ 0 := by rintro rfl; rw [pow_zero] at hte; rw [hte] at ht1; exact lt_irrefl _ ht1
  set u := π ^ e / algebraMap L T t
  have huK : u ∈ K := K.div_mem (pow_mem hπK e) (K.algebraMap_mem t)
  have hu1 : W.valuation u = 1 := by
    rw [map_div₀, map_pow, ← hte, div_self ((Valuation.ne_zero_iff _).2 ht0)]
  have h1 := valuation_aut_unit_eq_one W K σ hσW huK hu1
  rw [map_div₀, map_pow, AlgEquiv.commutes, map_div₀, map_pow, hte] at h1
  have h2 : W.valuation (σ π) ^ e = W.valuation π ^ e := by
    have hne : W.valuation π ^ e ≠ 0 := pow_ne_zero _ hvπ
    rw [div_eq_one_iff_eq hne] at h1; exact h1
  exact valueGroup_pow_left_injective W he h2

theorem valuation_aut_div_uniformizer_quotient_zpow (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W)
    (hres : ∀ w ∈ K, w ∈ W → ∃ c : k, W.valuation (w - algebraMap L T (algebraMap k L c)) < 1)
    (σ : T ≃ₐ[L] T) (hσW : ∀ x ∈ K, σ x ∈ W ↔ x ∈ W) {π : T} (hπK : π ∈ K) (hπ0 : π ≠ 0)
    {y : T} (hy : y ∈ K) (hy0 : y ≠ 0) {j : ℤ} (hj : W.valuation y = W.valuation π ^ j) :
    W.valuation ((σ y / y) / (σ π / π) ^ j - 1) < 1 := by
  have hvπ : W.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 hπ0
  set u := y / π ^ j
  have huK : u ∈ K := K.div_mem hy (K.pow_mem hπK j)
  have hu1 : W.valuation u = 1 := by
    rw [map_div₀, map_zpow₀, hj, div_self (zpow_ne_zero _ hvπ)]
  have key := valuation_aut_div_unit_sub_one_lt_one W K hk hres σ hσW huK hu1
  have hσπ : σ π ≠ 0 := (map_ne_zero σ).2 hπ0
  have e1 : σ u / u = (σ y / y) / (σ π / π) ^ j := by
    simp only [u, map_div₀, map_zpow₀, div_zpow]
    have h1 : π ^ j ≠ 0 := zpow_ne_zero _ hπ0
    have h2 : (σ π) ^ j ≠ 0 := zpow_ne_zero _ hσπ
    generalize π ^ j = B at h1 ⊢
    generalize (σ π) ^ j = A at h2 ⊢
    field_simp
  rwa [← e1]

end

end G
end PadicSections
