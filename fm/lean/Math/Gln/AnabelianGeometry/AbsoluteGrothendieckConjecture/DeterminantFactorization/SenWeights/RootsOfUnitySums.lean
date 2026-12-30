import Mathlib

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights

open Polynomial

def signedBinomialCoeff (k a : ℕ) : ℤ := (-1) ^ (k - a) * (k.choose a : ℤ)

theorem sum_range_binomialTerm_eq_zero (k : ℕ) (hk : 1 ≤ k) : ∑ a ∈ Finset.range (k + 1), signedBinomialCoeff k a = 0 := by
  have h := add_pow (1 : ℤ) (-1) k
  rw [add_neg_cancel, zero_pow (by omega : k ≠ 0)] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [signedBinomialCoeff]

theorem signedBinomialCoeff_succ_mul (K b : ℕ) :
    signedBinomialCoeff (K + 1) (b + 1) * ((b + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ) * signedBinomialCoeff K b := by
  have h := Nat.add_one_mul_choose_eq K b
  unfold signedBinomialCoeff
  rw [Nat.add_sub_add_right]
  have h' : ((K + 1 : ℕ) : ℤ) * (K.choose b : ℤ) = ((K + 1).choose (b + 1) : ℤ) * ((b + 1 : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at h' ⊢
  linear_combination (-(-1 : ℤ) ^ (K - b)) * h'

theorem sum_signedBinomialCoeff_mul (k : ℕ) (hk : 1 ≤ k) :
    ∑ a ∈ Finset.range (k + 1), signedBinomialCoeff k a * (a : ℤ) = if k = 1 then 1 else 0 := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  have e : ∀ b ∈ Finset.range (K + 1),
      signedBinomialCoeff (K + 1) (b + 1) * ((b + 1 : ℕ) : ℤ) = ((K + 1 : ℕ) : ℤ) * signedBinomialCoeff K b :=
    fun b _ => signedBinomialCoeff_succ_mul K b
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · subst h0
    simp [signedBinomialCoeff]
  · rw [sum_range_binomialTerm_eq_zero K hpos, mul_zero, if_neg (by omega)]

theorem sub_one_pow_eq_sum_signedBinomialCoeff {R : Type} [CommRing R] (x : R) (k : ℕ) (hk : 1 ≤ k) :
    (x - 1) ^ k = ∑ a ∈ Finset.range (k + 1), ((signedBinomialCoeff k a : ℤ) : R) * (x ^ a - 1) := by
  have h1 : (x - 1) ^ k = ∑ a ∈ Finset.range (k + 1), ((signedBinomialCoeff k a : ℤ) : R) * x ^ a := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [signedBinomialCoeff, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    ring
  have h0 : ∑ a ∈ Finset.range (k + 1), ((signedBinomialCoeff k a : ℤ) : R) = 0 := by
    rw [← Int.cast_sum, sum_range_binomialTerm_eq_zero k hk, Int.cast_zero]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ← h1, h0, sub_zero]

theorem sum_nthRootsFinset_pow {K : Type} [Field K] {N : ℕ} (hN : 0 < N) {ζ0 : K} (hζ0 : IsPrimitiveRoot ζ0 N)
    (j : ℕ) : ∑ ζ ∈ nthRootsFinset N (1 : K), ζ ^ j = if N ∣ j then (N : K) else 0 := by
  split_ifs with hd
  · have h1 : ∀ ζ ∈ nthRootsFinset N (1 : K), ζ ^ j = 1 := by
      intro ζ hζ
      rw [Polynomial.mem_nthRootsFinset hN] at hζ
      obtain ⟨q, rfl⟩ := hd
      rw [pow_mul, hζ, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hζ0.card_nthRootsFinset, nsmul_eq_mul, mul_one]
  · have hne : ζ0 ^ j ≠ 1 := fun h => hd ((hζ0.pow_eq_one_iff_dvd j).1 h)
    have h0 : ζ0 ≠ 0 := hζ0.ne_zero hN.ne'
    have hsum : ∑ ζ ∈ nthRootsFinset N (1 : K), (ζ0 * ζ) ^ j =
        ∑ ζ ∈ nthRootsFinset N (1 : K), ζ ^ j := by
      refine Finset.sum_nbij' (fun ζ => ζ0 * ζ) (fun ζ => ζ0⁻¹ * ζ) ?_ ?_ ?_ ?_ ?_
      · intro ζ hζ
        rw [Polynomial.mem_nthRootsFinset hN] at hζ ⊢
        rw [mul_pow, hζ0.pow_eq_one, hζ, one_mul]
      · intro ζ hζ
        rw [Polynomial.mem_nthRootsFinset hN] at hζ ⊢
        rw [mul_pow, inv_pow, hζ0.pow_eq_one, hζ, inv_one, one_mul]
      · intro ζ _
        rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
      · intro ζ _
        rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      · intro ζ _
        rfl
    have e : (ζ0 ^ j - 1) * ∑ ζ ∈ nthRootsFinset N (1 : K), ζ ^ j = 0 := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      simp only [← mul_pow] at hsum ⊢
      rw [hsum, sub_self]
    exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hne)

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
