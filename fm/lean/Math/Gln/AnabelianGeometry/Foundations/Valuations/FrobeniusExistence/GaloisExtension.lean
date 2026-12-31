import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Congruence
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.QuotientOfIntegral

namespace PadicSections
namespace G

variable {K E : Type*} [Field K] [Field E] [Algebra K E] (A : ValuationSubring K) [Algebra A E]
  [IsScalarTower A K E]

theorem exists_frobenius_at_valuationSubring [IsGalois K E] (w : ValuationSubring E)
    (hw : w.comap (algebraMap K E) = A) [Finite (IsLocalRing.ResidueField A)] (k : ℕ) :
    ∃ τ : E ≃ₐ[K] E, (∀ e : E, τ e ∈ w ↔ e ∈ w) ∧ ∀ e ∈ w,
      w.valuation (τ e - e ^ (Nat.card (IsLocalRing.ResidueField A) ^ k)) < 1 := by
  obtain ⟨τ, hτ⟩ := exists_frobenius_congr_on_integral A w hw k
  set N := Nat.card (IsLocalRing.ResidueField A) ^ k with hN
  have hN0 : N ≠ 0 := (pow_pos Nat.card_pos k).ne'
  set v := w.valuation
  have h1 : ∀ e ∈ w, τ e ∈ w ∧ v (τ e - e ^ N) < 1 := by
    intro e he
    obtain ⟨t, ht, hte, hvt⟩ := exists_integral_unit_denominator A w hw e (Algebra.IsAlgebraic.isAlgebraic e) he
    have h_t := hτ t ht
    have h_b := hτ (t * e) hte
    have hvtN : v (t ^ N) = 1 := by rw [map_pow, hvt, one_pow]
    have hvτt : v (τ t) = 1 := by
      have : τ t = (τ t - t ^ N) + t ^ N := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hvtN]; exact h_t), hvtN]
    have hbw : v ((t * e) ^ N) ≤ 1 := by
      rw [map_pow]; exact pow_le_one₀ zero_le ((w.valuation_le_one_iff _).2
        (mem_valuationSubring_of_isIntegral_comap A w hw hte))
    have hvτb : v (τ (t * e)) ≤ 1 := by
      have : τ (t * e) = (τ (t * e) - (t * e) ^ N) + (t * e) ^ N := by ring
      rw [this]
      exact (Valuation.map_add _ _ _).trans (max_le h_b.le hbw)
    have hτt0 : τ t ≠ 0 := by
      intro h; rw [h, map_zero] at hvτt; exact zero_ne_one hvτt
    have hmul : τ (t * e) = τ t * τ e := map_mul τ t e
    constructor
    · rw [← w.valuation_le_one_iff]
      have : v (τ (t * e)) = v (τ t) * v (τ e) := by rw [hmul, map_mul]
      rw [hvτt, one_mul] at this
      rw [← this]; exact hvτb
    · have hid : (τ e - e ^ N) * (τ t * t ^ N) =
          (τ (t * e) - (t * e) ^ N) * t ^ N - (t * e) ^ N * (τ t - t ^ N) := by
        rw [hmul]; ring
      have hlt : v ((τ (t * e) - (t * e) ^ N) * t ^ N - (t * e) ^ N * (τ t - t ^ N)) < 1 := by
        apply Valuation.map_sub_lt
        · rw [map_mul, hvtN, mul_one]; exact h_b
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hbw) h_t
      rw [← hid, map_mul, map_mul, hvτt, hvtN, one_mul, mul_one] at hlt
      exact hlt
  refine ⟨τ, fun e => ⟨fun hτe => ?_, fun he => (h1 e he).1⟩, fun e he => (h1 e he).2⟩
  by_contra he
  have he0 : e ≠ 0 := by rintro rfl; exact he w.zero_mem
  have hv1 : 1 < v e := by
    have := he; rw [← w.valuation_le_one_iff, not_le] at this; exact this
  have hvi : v e⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv1
  have hinv := (h1 e⁻¹ ((w.valuation_le_one_iff _).1 hvi.le)).2
  have hpow : v (e⁻¹ ^ N) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hvi hN0
  have hτi : v (τ e⁻¹) < 1 := by
    have : τ e⁻¹ = (τ e⁻¹ - e⁻¹ ^ N) + e⁻¹ ^ N := by ring
    rw [this]; exact Valuation.map_add_lt _ hinv hpow
  rw [map_inv₀, map_inv₀] at hτi
  have hτe1 : v (τ e) ≤ 1 := (w.valuation_le_one_iff _).2 hτe
  have hτe0 : v (τ e) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact (map_ne_zero τ).2 he0
  exact absurd hτi (not_lt.2 (one_le_inv₀ (zero_lt_iff.2 hτe0) |>.2 hτe1))

end G
end PadicSections
