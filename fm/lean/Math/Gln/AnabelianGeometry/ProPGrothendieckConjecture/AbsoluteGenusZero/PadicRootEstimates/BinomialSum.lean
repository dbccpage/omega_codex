import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.Defs

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical
open Polynomial Finset

theorem roots_nodup {K : Type} [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) {t : K}
    (ht : t ≠ 0) : (nthRoots n t).Nodup := by
  unfold nthRoots
  exact nodup_roots (separable_X_pow_sub_C t (Nat.cast_ne_zero.mpr hn.ne') ht)

theorem nthRootsFinset_val_eq_nthRoots {K : Type} [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) {t : K}
    (ht : t ≠ 0) : (nthRootsFinset n t).val = nthRoots n t := by
  rw [nthRootsFinset_def, Multiset.toFinset_val, (roots_nodup hn ht).dedup]

theorem card_nthRootsFinset_of_isAlgClosed {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n)
    {t : K} (ht : t ≠ 0) : (nthRootsFinset n t).card = n := by
  rw [Finset.card_def, nthRootsFinset_val_eq_nthRoots hn ht, nthRoots, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_X_pow_sub_C]

theorem prod_sub_nthRootsFinset_eq {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n)
    {t : K} (ht : t ≠ 0) (z : K) : ∏ u ∈ nthRootsFinset n t, (z - u) = z ^ n - t := by
  rw [Finset.prod_eq_multiset_prod, nthRootsFinset_val_eq_nthRoots hn ht, nthRoots]
  have h := (IsAlgClosed.splits ((X : K[X]) ^ n - C t)).eval_eq_prod_roots_of_monic
    (monic_X_pow_sub_C t hn.ne') z
  simp only [eval_sub, eval_pow, eval_X, eval_C] at h
  exact h.symm

theorem sum_one_div_sub_nthRootsFinset {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n)
    {t : K} (ht : t ≠ 0) (z : K) (hz : z ^ n ≠ t) :
    ∑ u ∈ nthRootsFinset n t, 1 / (z - u) = n * z ^ (n - 1) / (z ^ n - t) := by
  rw [Finset.sum_eq_multiset_sum, nthRootsFinset_val_eq_nthRoots hn ht, nthRoots]
  have hne : eval z ((X : K[X]) ^ n - C t) ≠ 0 := by
    simpa [sub_eq_zero] using hz
  have h := (IsAlgClosed.splits ((X : K[X]) ^ n - C t)).eval_derivative_div_eval_of_ne_zero hne
  rw [← h]
  simp [derivative_X_pow]

theorem sum_alternating_choose_add_mul_eq_zero (j p : ℕ) (hj : j ≠ 0) :
    ∑ i ∈ range (j + 1), ((-1) ^ i * (j.choose i : ℤ) +
      p * (if i = 0 then -((j : ℤ) * 2 ^ j) else 2 ^ j)) = 0 := by
  rw [sum_add_distrib, Int.alternating_sum_range_choose_of_ne hj, ← mul_sum, sum_range_succ']
  simp

end ProPGrothendieck.AbsoluteGenusZero
