import Mathlib

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open MvPowerSeries Finsupp

variable {K : Type*} [Field K] [CharZero K] {σ : Type*} [DecidableEq σ]

theorem coeff_pderiv_iter (i : σ) (k : ℕ) (f : MvPowerSeries σ K) (I : σ →₀ ℕ) :
    coeff I ((pderiv (R := K) i)^[k] f) = ((I i + k).descFactorial k : K) * coeff (I + single i k) f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coeff_pderiv, show I i + (k + 1) = (I i + k) + 1 by ring,
      Nat.succ_descFactorial_succ]
    have h1 : I + single i k + single i 1 = I + single i (k + 1) := by
      rw [add_assoc, ← single_add]
    have h2 : (I + single i k) i = I i + k := by simp
    rw [h1, h2]
    push_cast
    ring

theorem coeff_X_pow_mul_eq_ite (i : σ) (k : ℕ) (φ : MvPowerSeries σ K) (I : σ →₀ ℕ) :
    coeff I (X i ^ k * φ) = if single i k ≤ I then coeff (I - single i k) φ else 0 := by
  rw [X_pow_eq, coeff_monomial_mul, one_mul]

theorem coeff_X_pow_mul_iterate_pderiv (i : σ) (k : ℕ) (f : MvPowerSeries σ K) (I : σ →₀ ℕ) :
    coeff I (X i ^ k * (pderiv (R := K) i)^[k] f) = ((I i).descFactorial k : K) * coeff I f := by
  rw [coeff_X_pow_mul_eq_ite]
  split_ifs with h
  · rw [coeff_pderiv_iter, tsub_add_cancel_of_le h]
    have hk : k ≤ I i := by simpa using (Finsupp.single_le_iff.1 h)
    have h3 : (I - single i k) i = I i - k := by simp
    rw [h3, Nat.sub_add_cancel hk]
  · have hk : I i < k := by
      by_contra hc
      exact h (Finsupp.single_le_iff.2 (by simpa using not_lt.1 hc))
    rw [(Nat.descFactorial_eq_zero_iff_lt).2 hk]
    simp

noncomputable def signedTaylorTerm (i : σ) (f : MvPowerSeries σ K) (k : ℕ) : MvPowerSeries σ K :=
  MvPowerSeries.C ((-1 : K) ^ k * ((k.factorial : ℕ) : K)⁻¹) * (X i ^ k * (pderiv (R := K) i)^[k] f)

theorem coeff_signedTaylorTerm (i : σ) (f : MvPowerSeries σ K) (k : ℕ) (I : σ →₀ ℕ) :
    coeff I (signedTaylorTerm i f k) = ((-1 : K) ^ k * ((I i).choose k : K)) * coeff I f := by
  rw [signedTaylorTerm, coeff_C_mul, coeff_X_pow_mul_iterate_pderiv, Nat.descFactorial_eq_factorial_mul_choose]
  have hk : ((k.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  push_cast
  field_simp

theorem coeff_taySum (i : σ) (f : MvPowerSeries σ K) (N : ℕ) (I : σ →₀ ℕ) :
    coeff I (∑ k ∈ Finset.range (N + 1), signedTaylorTerm i f k) =
      (((∑ k ∈ Finset.range (N + 1), ((-1) ^ k * ((I i).choose k : ℤ))) : ℤ) : K) * coeff I f := by
  rw [map_sum]
  simp_rw [coeff_signedTaylorTerm]
  rw [← Finset.sum_mul]
  push_cast
  rfl

theorem altSum_zero (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), ((-1) ^ k * ((0 : ℕ).choose k : ℤ))) = 1 := by
  rw [Finset.sum_range_succ']
  simp

theorem altSum_mid {i N : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ N) :
    (∑ k ∈ Finset.range (N + 1), ((-1) ^ k * (i.choose k : ℤ))) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Int.alternating_sum_range_choose_eq_choose, Nat.choose_eq_zero_of_lt (by omega)]
  simp

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
