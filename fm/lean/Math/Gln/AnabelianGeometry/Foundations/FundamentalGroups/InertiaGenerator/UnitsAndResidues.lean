import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Congruences
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.FiniteOrderAutomorphism

namespace PadicSections
namespace G

section
variable {k L T : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra L T]
  (W : ValuationSubring T) (K : IntermediateField L T)

theorem valuation_aut_lt_one_iff₂ (σ : T ≃ₐ[L] T) (hσW : ∀ x ∈ K, σ x ∈ W ↔ x ∈ W) {x : T} (hx : x ∈ K) :
    W.valuation (σ x) < 1 ↔ W.valuation x < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀,
    hσW _ (K.inv_mem hx), map_eq_zero_iff _ σ.injective]

theorem valuation_map_sub_one_lt_one (σ : T ≃ₐ[L] T) (hσW : ∀ x ∈ K, σ x ∈ W ↔ x ∈ W) {x : T} (hx : x ∈ K)
    (h : W.valuation (x - 1) < 1) : W.valuation (σ x - 1) < 1 := by
  have := (valuation_aut_lt_one_iff₂ W K σ hσW (K.sub_mem hx K.one_mem)).2 h
  rwa [map_sub, map_one] at this

theorem valuation_aut_unit_eq_one (σ : T ≃ₐ[L] T) (hσW : ∀ x ∈ K, σ x ∈ W ↔ x ∈ W) {u : T} (hu : u ∈ K)
    (hu1 : W.valuation u = 1) : W.valuation (σ u) = 1 := by
  have h1 : W.valuation (σ u) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, hσW u hu, ← ValuationSubring.valuation_le_one_iff]
    exact hu1.le
  refine le_antisymm h1 (not_lt.1 fun h => ?_)
  rw [valuation_aut_lt_one_iff₂ W K σ hσW hu, hu1] at h
  exact lt_irrefl _ h

theorem valuation_aut_div_unit_sub_one_lt_one (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W)
    (hres : ∀ w ∈ K, w ∈ W → ∃ c : k, W.valuation (w - algebraMap L T (algebraMap k L c)) < 1)
    (σ : T ≃ₐ[L] T) (hσW : ∀ x ∈ K, σ x ∈ W ↔ x ∈ W) {u : T} (hu : u ∈ K)
    (hu1 : W.valuation u = 1) : W.valuation (σ u / u - 1) < 1 := by
  obtain ⟨c, hc⟩ := hres u hu ((W.valuation_le_one_iff _).1 hu1.le)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, sub_zero, hu1] at hc
    exact lt_irrefl _ hc
  let i : k →+* T := (algebraMap L T).comp (algebraMap k L)
  have hζ : W.valuation (i c) = 1 := valuation_const_eq_one₅ i W hk hc0
  have hmem : u - algebraMap L T (algebraMap k L c) ∈ K :=
    K.sub_mem hu (K.algebraMap_mem _)
  have h2 := (valuation_aut_lt_one_iff₂ W K σ hσW hmem).2 hc
  rw [map_sub, AlgEquiv.commutes] at h2
  exact valuation_div_sub_one_lt_one_of_congr W hζ h2 hc

end

end G
end PadicSections
