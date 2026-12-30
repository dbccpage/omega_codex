import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Eigenvector

namespace PadicSections
namespace G

theorem valuation_const_eq_one₅ {k E : Type} [Field k] [Field E] (i : k →+* E) (W : ValuationSubring E)
    (hk : ∀ c : k, i c ∈ W) {c : k} (hc : c ≠ 0) : W.valuation (i c) = 1 := by
  have h1 : W.valuation (i c) ≤ 1 := (W.valuation_le_one_iff _).2 (hk c)
  have h2 : W.valuation (i c⁻¹) ≤ 1 := (W.valuation_le_one_iff _).2 (hk c⁻¹)
  have h0 : W.valuation (i c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero i).2 hc
  rw [map_inv₀, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem eq_one_of_valuation_div_sub_one_lt_one {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra L E]
    (W : ValuationSubring E) (hk : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W)
    (τ : E ≃ₐ[L] E) {N : ℕ} (hτ : τ ^ N = 1) {z : k} (hz : IsPrimitiveRoot z N)
    (hN : (N : k) ≠ 0) (h1 : ∀ y : E, y ≠ 0 → W.valuation (τ y / y - 1) < 1) : τ = 1 := by
  by_contra hne
  have : ∃ x, τ x ≠ x := by
    by_contra h
    push Not at h
    exact hne (AlgEquiv.ext h)
  obtain ⟨x, hx⟩ := this
  let i : k →+* E := (algebraMap L E).comp (algebraMap k L)
  have hc : ∀ c : k, τ.toRingEquiv (i c) = i c := fun c => τ.commutes _
  have hxN : (⇑τ.toRingEquiv)^[N] x = x := by
    have : (τ ^ N) x = x := by rw [hτ]; rfl
    rw [AlgEquiv.coe_pow] at this
    exact this
  obtain ⟨y, hy, j, hj0, hjN, hyj⟩ := exists_eigenvector_primitiveRoot_pow i τ.toRingEquiv hc hz hN hxN hx
  have hzj : z ^ j ≠ 1 := hz.pow_ne_one_of_pos_of_lt hj0.ne' hjN
  have hq : τ y / y - 1 = i (z ^ j - 1) := by
    have : τ y = i (z ^ j) * y := hyj
    rw [this, mul_div_assoc, div_self hy, mul_one, map_sub, map_one]
  have := h1 y hy
  rw [hq, valuation_const_eq_one₅ i W hk (sub_ne_zero.2 hzj)] at this
  exact lt_irrefl _ this

end G
end PadicSections
