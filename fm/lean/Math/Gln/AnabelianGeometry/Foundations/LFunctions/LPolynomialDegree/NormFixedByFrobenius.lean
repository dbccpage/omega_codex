import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.PlaceOrbits

noncomputable section

namespace PadicSections
namespace G
namespace ResidueValueFrobenius

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₂₆ {F : Type} [Field F] (V : ValuationSubring F) (x : F) :
    V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← V.valuation_le_one_iff, map_inv₀, not_le]
    have h0 : V.valuation x ≠ 0 := by simpa using hx
    constructor
    · intro h; exact one_lt_inv_iff₀.2 ⟨pos_iff_ne_zero.2 h0, h⟩
    · intro h; exact (one_lt_inv_iff₀.1 h).2

theorem valuation_ringHom_lt_one_iff {F : Type} [Field F] (V : ValuationSubring F) (τ : F →+* F)
    (hV : ∀ x, τ x ∈ V ↔ x ∈ V) (x : F) : V.valuation (τ x) < 1 ↔ V.valuation x < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₆, valuation_lt_one_iff_eq_zero_or_inv_notMem₂₆, ← map_inv₀, hV, map_eq_zero]

theorem residueValue_pow_eq_self {kb F : Type} [Field kb] [Field F] [Algebra kb F] (V : B.HPlace kb F)
    (τ : F →+* F) (hV : ∀ x, τ x ∈ V.1 ↔ x ∈ V.1) (f : F) (hf : τ f = f) (N : ℕ) (hN : N ≠ 0)
    (hc : ∀ a : kb, τ (algebraMap kb F a) = algebraMap kb F (a ^ N)) :
    ConstantBaseChange.residueValue V f ^ N = ConstantBaseChange.residueValue V f := by
  unfold ConstantBaseChange.residueValue
  split_ifs with h
  · set a := Classical.choose h
    have ha : V.1.valuation (f - algebraMap kb F a) < 1 := Classical.choose_spec h
    have hb : V.1.valuation (f - algebraMap kb F (a ^ N)) < 1 := by
      rw [← valuation_ringHom_lt_one_iff V.1 τ hV] at ha
      simpa [map_sub, hf, hc] using ha
    by_contra hne
    have hd : V.1.valuation (algebraMap kb F (a - a ^ N)) < 1 := by
      have : algebraMap kb F (a - a ^ N) =
          (f - algebraMap kb F (a ^ N)) - (f - algebraMap kb F a) := by
        rw [map_sub]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb ha)
    have hne' : a - a ^ N ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₂₆] at hd
    rcases hd with hd | hd
    · exact hne' ((map_eq_zero _).1 hd)
    · exact hd (by rw [← map_inv₀]; exact V.2.1 _)
  · exact zero_pow hN

theorem pow_fix {M : Type} [CommMonoid M] (y : M) (Q d : ℕ) (hQ : 1 ≤ Q) (hy : y ^ (Q ^ d) = y) :
    (y ^ ((Q ^ d - 1) / (Q - 1))) ^ Q = y ^ ((Q ^ d - 1) / (Q - 1)) := by
  set e := (Q ^ d - 1) / (Q - 1)
  have hdvd : Q - 1 ∣ Q ^ d - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow Q 1 d
  have he : e * (Q - 1) = Q ^ d - 1 := Nat.div_mul_cancel hdvd
  have hQd : 1 ≤ Q ^ d := Nat.one_le_pow _ _ hQ
  have h1 : (y ^ e) ^ Q = y ^ e * y ^ (Q ^ d - 1) := by
    rw [← he, ← pow_mul, ← pow_add]; congr 1
    obtain ⟨r, rfl⟩ : ∃ r, Q = r + 1 := ⟨Q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [h1]
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · have : Q ^ d - 1 = 0 := by rw [← he, h0, zero_mul]
    rw [this, pow_zero, mul_one]
  · obtain ⟨e', he'⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [he', pow_succ, mul_assoc, ← pow_succ', Nat.sub_add_cancel hQd, hy]

end ResidueValueFrobenius
end G
end PadicSections
