import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open Polynomial

open Classical in
theorem rootMultiplicity_X_sub_C_pow_eq_ite {K : Type} [Field K] (r b : K) (n : ℕ) :
    rootMultiplicity r ((X - C b) ^ n) = if r = b then n else 0 := by
  split_ifs with h
  · subst h; exact rootMultiplicity_X_sub_C_pow r n
  · apply rootMultiplicity_eq_zero
    simp [IsRoot, sub_ne_zero.2 h]

theorem rootMultiplicity_pow_eq_mul {K : Type} [Field K] (r : K) (P : K[X]) (hP : P ≠ 0) (n : ℕ) :
    rootMultiplicity r (P ^ n) = n * rootMultiplicity r P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hP) hP), ih]
    ring

open Classical in
theorem dvd_exponents_of_pow_eq_pow_mul_linear {K : Type} [Field K] (c : K) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (N : ℕ) (hN : 1 ≤ N)
    (e : Fin 3 → ℕ) (P Q : K[X]) (hQ : Q ≠ 0)
    (h : P ^ N = Q ^ N * ((X - C 0) ^ e 0 * (X - C 1) ^ e 1 * (X - C c) ^ e 2)) :
    ∀ w, N ∣ e w := by
  have hG : ((X - C 0) ^ e 0 * (X - C 1) ^ e 1 * (X - C c) ^ e 2 : K[X]) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact pow_ne_zero _ (X_sub_C_ne_zero _)
  have hR : Q ^ N * ((X - C 0) ^ e 0 * (X - C 1) ^ e 1 * (X - C c) ^ e 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hQ) hG
  have hP : P ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h
    exact hR h.symm
  have key : ∀ r : K, N * rootMultiplicity r P = N * rootMultiplicity r Q +
      ((if r = 0 then e 0 else 0) + (if r = 1 then e 1 else 0) + (if r = c then e 2 else 0)) := by
    intro r
    have := congrArg (rootMultiplicity r) h
    rwa [rootMultiplicity_pow_eq_mul r P hP, rootMultiplicity_mul hR, rootMultiplicity_pow_eq_mul r Q hQ,
      rootMultiplicity_mul hG, rootMultiplicity_mul (left_ne_zero_of_mul hG),
      rootMultiplicity_X_sub_C_pow_eq_ite, rootMultiplicity_X_sub_C_pow_eq_ite, rootMultiplicity_X_sub_C_pow_eq_ite] at this
  have hd : ∀ (r : K) (x : ℕ), N * rootMultiplicity r P = N * rootMultiplicity r Q + x → N ∣ x :=
    fun r x hx => (Nat.dvd_add_right (dvd_mul_right N _)).1 (hx ▸ dvd_mul_right N _)
  intro w
  fin_cases w
  · have := key 0
    rw [if_pos rfl, if_neg zero_ne_one, if_neg (Ne.symm hc0), add_zero, add_zero] at this
    exact hd 0 _ this
  · have := key 1
    rw [if_neg one_ne_zero, if_pos rfl, if_neg (Ne.symm hc1), add_zero, zero_add] at this
    exact hd 1 _ this
  · have := key c
    rw [if_neg hc0, if_neg hc1, if_pos rfl, zero_add, zero_add] at this
    exact hd c _ this

theorem dvd_exponents_of_transcendental {K L : Type} [Field K] [Field L] [Algebra K L] (z : L) (hz : Transcendental K z)
    (c : K) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (N : ℕ) (hN : 1 ≤ N) (e : Fin 3 → ℕ) (Y : L) (hY0 : Y ≠ 0)
    (P Q : K[X]) (hPQ : Y = aeval z P / aeval z Q)
    (hY : Y ^ N = z ^ e 0 * (z - 1) ^ e 1 * (z - algebraMap K L c) ^ e 2) : ∀ w, N ∣ e w := by
  have hQz : aeval z Q ≠ 0 := fun h0 => hY0 (by rw [hPQ, h0, div_zero])
  have hQ : Q ≠ 0 := fun h0 => hQz (by rw [h0, map_zero])
  refine dvd_exponents_of_pow_eq_pow_mul_linear c hc0 hc1 N hN e P Q hQ ?_
  have hev : aeval z (P ^ N - Q ^ N * ((X - C 0) ^ e 0 * (X - C 1) ^ e 1 * (X - C c) ^ e 2)) = 0 := by
    have h1 : aeval z P = Y * aeval z Q := by rw [hPQ, div_mul_cancel₀ _ hQz]
    simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, map_zero, sub_zero, map_one, h1, mul_pow, hY]
    ring
  by_contra hne
  exact hz ⟨_, sub_ne_zero.2 hne, hev⟩

end SUnitExceptionalSet
end G
end PadicSections
