import Mathlib

namespace PadicSections
namespace G

theorem glGeoA4_le_one {F : Type} [Field F] (U : ValuationSubring F) {l : ℕ} (hl0 : l ≠ 0)
    {ζ : F} (hζ : ζ ^ l = 1) : U.valuation ζ ≤ 1 := by
  by_contra h
  have h2 := one_lt_pow₀ (not_le.1 h) hl0
  rw [← map_pow, hζ, map_one] at h2
  exact lt_irrefl _ h2

theorem glGeoA4_root {F : Type} [Field F] (U : ValuationSubring F) {l : ℕ} (hl0 : l ≠ 0)
    (hlu : U.valuation (l : F) = 1) {ζ : F} (hζ : ζ ^ l = 1) (h1 : U.valuation (ζ - 1) < 1) :
    ζ = 1 := by
  by_contra hne
  have hne' : ζ - 1 ≠ 0 := sub_ne_zero.2 hne
  have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := by
    have h := geom_sum_mul ζ l
    rw [hζ, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right hne'
  have hz := glGeoA4_le_one U hl0 hζ
  have hterm : ∀ i ∈ Finset.range l, U.valuation (ζ ^ i - 1) < 1 := by
    intro i _
    rw [← geom_sum_mul ζ i, map_mul]
    have hs : U.valuation (∑ j ∈ Finset.range i, ζ ^ j) ≤ 1 :=
      Valuation.map_sum_le _ (fun j _ => by rw [map_pow]; exact pow_le_one₀ zero_le hz)
    calc U.valuation (∑ j ∈ Finset.range i, ζ ^ j) * U.valuation (ζ - 1)
        ≤ 1 * U.valuation (ζ - 1) := mul_le_mul_of_nonneg_right hs zero_le
      _ = U.valuation (ζ - 1) := one_mul _
      _ < 1 := h1
  have htot := Valuation.map_sum_lt U.valuation one_ne_zero hterm
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, zero_sub,
    Valuation.map_neg, nsmul_eq_mul, mul_one, hlu] at htot
  exact lt_irrefl _ htot

end G
end PadicSections
