import Mathlib

namespace PadicSections
namespace G

open Polynomial

variable {k K : Type} [Field k] [Field K]

theorem vEvOrd_pow_lt (O : ValuationSubring K) (s : K) (hs1 : O.valuation s < 1)
    (hs0 : O.valuation s ≠ 0) {a b : ℕ} (hab : a < b) :
    O.valuation s ^ b < O.valuation s ^ a := by
  have h0 : 0 < O.valuation s := zero_lt_iff.2 hs0
  exact pow_lt_pow_right_of_lt_one₀ h0 hs1 hab

theorem vEvOrd_lead (O : ValuationSubring K) (ι : k →+* ↥O)
    (hι : ∀ c : k, c ≠ 0 → O.valuation ((ι c : O) : K) = 1) (b : k[X]) (s : O)
    (hs1 : O.valuation (s : K) < 1) (i0 : ℕ) (hlow : ∀ i < i0, b.coeff i = 0) (hi0 : b.coeff i0 ≠ 0) :
    O.valuation (((b.map ι).eval s : O) : K) = O.valuation (s : K) ^ i0 := by
  obtain ⟨b', rfl⟩ := (X_pow_dvd_iff).2 hlow
  have hb0 : b'.coeff 0 ≠ 0 := by
    rwa [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at hi0
  rw [Polynomial.map_mul, eval_mul, Polynomial.map_pow, map_X, eval_pow, eval_X]
  obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub s 0 (b'.map ι)
  rw [sub_zero, ← coeff_zero_eq_eval_zero, coeff_map] at hr
  have he : (b'.map ι).eval s = ι (b'.coeff 0) + s * r := by rw [← hr]; ring
  rw [he]
  push_cast
  rw [map_mul, map_pow]
  have hlt : O.valuation ((s : K) * (r : K)) < O.valuation ((ι (b'.coeff 0) : O) : K) := by
    rw [hι _ hb0, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one r)) hs1
  have hv : O.valuation (((ι (b'.coeff 0) : O) : K) + (s : K) * (r : K)) = 1 := by
    rw [← hι _ hb0]
    first | exact Valuation.map_add_eq_of_lt_right _ hlt | exact Valuation.map_add_eq_of_lt_left _ hlt
  rw [hv, mul_one]

theorem vEvOrd_main (O : ValuationSubring K) (ι : k →+* ↥O)
    (hι : ∀ c : k, c ≠ 0 → O.valuation ((ι c : O) : K) = 1) (b : k[X]) (s g : O)
    (hs1 : O.valuation (s : K) < 1) (hs0 : O.valuation (s : K) ≠ 0) (L n : ℕ) (hn : n < L)
    (happ : O.valuation (((g - (b.map ι).eval s) : O) : K) ≤ O.valuation (s : K) ^ L)
    (hg : O.valuation (g : K) = O.valuation (s : K) ^ n) :
    (∀ i < n, b.coeff i = 0) ∧ b.coeff n ≠ 0 := by
  classical
  have hpl := fun {a c : ℕ} (h : a < c) => vEvOrd_pow_lt O (s : K) hs1 hs0 h
  by_cases hex : ∃ i, i < L ∧ b.coeff i ≠ 0
  · set i0 := Nat.find hex with hi0d
    have hi0 : i0 < L ∧ b.coeff i0 ≠ 0 := Nat.find_spec hex
    have hlow : ∀ i < i0, b.coeff i = 0 := by
      intro i hi
      by_contra h
      exact Nat.find_min hex hi ⟨lt_trans hi hi0.1, h⟩
    have hv := vEvOrd_lead O ι hι b s hs1 i0 hlow hi0.2
    have hsplit : (((b.map ι).eval s : O) : K) = (g : K) - ((g - (b.map ι).eval s : O) : K) := by
      push_cast; ring
    have hgsplit : (g : K) = ((g - (b.map ι).eval s : O) : K) + (((b.map ι).eval s : O) : K) := by
      push_cast; ring
    rcases lt_trichotomy i0 n with h | h | h
    · exfalso
      have : O.valuation (((b.map ι).eval s : O) : K) < O.valuation (s : K) ^ i0 := by
        rw [hsplit]
        refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
        · rw [hg]; exact hpl h
        · exact lt_of_le_of_lt happ (hpl (lt_trans h hn))
      rw [hv] at this; exact lt_irrefl _ this
    · subst h; exact ⟨hlow, hi0.2⟩
    · exfalso
      have : O.valuation (g : K) < O.valuation (s : K) ^ n := by
        rw [hgsplit]
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · exact lt_of_le_of_lt happ (hpl hn)
        · rw [hv]; exact hpl h
      rw [hg] at this; exact lt_irrefl _ this
  · exfalso
    push Not at hex
    obtain ⟨b', hb'⟩ : (X : k[X]) ^ L ∣ b := X_pow_dvd_iff.2 (fun i hi => hex i hi)
    have hbs : O.valuation (((b.map ι).eval s : O) : K) ≤ O.valuation (s : K) ^ L := by
      rw [hb', Polynomial.map_mul, eval_mul, Polynomial.map_pow, map_X, eval_pow, eval_X]
      push_cast
      rw [map_mul, map_pow]
      exact mul_le_of_le_one_right' (O.valuation_le_one _)
    have hgsplit : (g : K) = ((g - (b.map ι).eval s : O) : K) + (((b.map ι).eval s : O) : K) := by
      push_cast; ring
    have : O.valuation (g : K) < O.valuation (s : K) ^ n := by
      rw [hgsplit]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt happ (hpl hn))
        (lt_of_le_of_lt hbs (hpl hn)))
    rw [hg] at this; exact lt_irrefl _ this

end G
end PadicSections
