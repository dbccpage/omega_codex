import Mathlib

namespace PadicSections
namespace G

theorem valuation_eq_one_of_mem_of_inv_mem₂₁ {E : Type} [Field E] (W : ValuationSubring E) {x : E} (hx : x ≠ 0)
    (h1 : x ∈ W) (h2 : x⁻¹ ∈ W) : W.valuation x = 1 := by
  have a := (W.valuation_le_one_iff x).2 h1
  have b := (W.valuation_le_one_iff x⁻¹).2 h2
  rw [map_inv₀] at b
  have h0 : W.valuation x ≠ 0 := by simpa using hx
  apply le_antisymm a
  by_contra hc
  rw [not_le] at hc
  have := one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h0, hc⟩
  exact absurd b (not_le.2 this)

theorem mem_of_val_one {E : Type} [Field E] (W : ValuationSubring E) {x : E}
    (h : W.valuation x = 1) : x ∈ W ∧ x⁻¹ ∈ W := by
  refine ⟨(W.valuation_le_one_iff x).1 h.le, (W.valuation_le_one_iff x⁻¹).1 ?_⟩
  rw [map_inv₀, h, inv_one]

theorem valuation_eq_one_of_pow₃ {E : Type} [Field E] (W : ValuationSubring E) {u : E} {n : ℕ}
    (hn : n ≠ 0) (h : W.valuation (u ^ n) = 1) : W.valuation u = 1 := by
  rw [map_pow] at h
  rcases lt_trichotomy (W.valuation u) 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 hn).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 hn).ne'

theorem exists_algebraMap_eq_of_pow_eq_one₃ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E]
    {n : ℕ} (hn : 0 < n) {z : E} (hz : z ^ n = 1) : ∃ c : k, algebraMap k E c = z := by
  have hint : IsIntegral k z := IsIntegral.of_pow hn (by rw [hz]; exact isIntegral_one)
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k z hdeg
  exact ⟨c, hc⟩

end G
end PadicSections
