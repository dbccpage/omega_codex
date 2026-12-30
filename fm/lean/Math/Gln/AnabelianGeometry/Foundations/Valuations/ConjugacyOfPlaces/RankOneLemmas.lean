import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.IntegralValuePower
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence

namespace PadicSections
namespace G

open B

theorem valuation_le_iff_mul_inv_mem₂ {K : Type} [Field K] (R : ValuationSubring K) {a b : K} (hb : b ≠ 0) :
    R.valuation a ≤ R.valuation b ↔ a * b⁻¹ ∈ R := by
  have hb0 : 0 < R.valuation b := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hb
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, mul_inv_le_iff₀ hb0, one_mul]

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem comap_algebraMap_valuation_le_iff (W : ValuationSubring A) {a b : E} (hb : b ≠ 0) :
    (W.comap (algebraMap E A)).valuation a ≤ (W.comap (algebraMap E A)).valuation b ↔
      W.valuation (algebraMap E A a) ≤ W.valuation (algebraMap E A b) := by
  have hb' : algebraMap E A b ≠ 0 := (map_ne_zero _).2 hb
  rw [valuation_le_iff_mul_inv_mem₂ _ hb, valuation_le_iff_mul_inv_mem₂ _ hb', ValuationSubring.mem_comap, map_mul,
    map_inv₀]

theorem algebraMap_finite_field_mem_valuationSubring {ka : Type} [Field ka] [Algebra ka E] [Finite ka]
    (W : ValuationSubring A) (c : ka) : algebraMap E A (algebraMap ka E c) ∈ W := by
  classical
  letI := Fintype.ofFinite ka
  have hq : (algebraMap E A (algebraMap ka E c)) ^ Fintype.card ka =
      algebraMap E A (algebraMap ka E c) := by
    rw [← map_pow, ← map_pow, FiniteField.pow_card]
  by_contra hb
  have h1 : 1 < W.valuation (algebraMap E A (algebraMap ka E c)) := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hb
  have h2 : 1 < Fintype.card ka := Fintype.one_lt_card
  have h3 := lt_self_pow₀ h1 h2
  rw [← map_pow, hq] at h3
  exact lt_irrefl _ h3

theorem valuation_eq_one_of_mem_of_inv_mem₁₁ (W : ValuationSubring A) {u : A} (hu : u ≠ 0) (h1 : u ∈ W)
    (h2 : u⁻¹ ∈ W) : W.valuation u = 1 := by
  have hv1 := (ValuationSubring.valuation_le_one_iff W u).2 h1
  have hv2 := (ValuationSubring.valuation_le_one_iff W u⁻¹).2 h2
  have h0 : 0 < W.valuation u := by rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hu
  rw [map_inv₀, inv_le_one₀ h0] at hv2
  exact le_antisymm hv1 hv2

end G
end PadicSections
