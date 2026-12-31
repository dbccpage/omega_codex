import Mathlib

open Polynomial Finset
open scoped Classical

namespace GeneralLinearForms.Link.ST.Var

theorem eq_zero_of_sums {T : Finset ℂ} {w : ℂ → ℂ} (h : ∀ m, ∑ z ∈ T, w z * z ^ m = 0) {z : ℂ} (hz : z ∈ T) : w z = 0 := by
  have all (R : ℂ[X]) : ∑ y ∈ T, w y * R.eval y = 0 := by
    simp only [eval_eq_sum_range, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    have := congr(R.coeff k * $(h k))
    rw [mul_sum, mul_zero] at this
    exact (sum_congr rfl fun _ _ => by ring).trans this
  have := all (∏ y ∈ T.erase z, (X - C y))
  rw [sum_eq_single_of_mem z hz fun y hy ne => by
    rw [eval_prod, prod_eq_zero (mem_erase.2 ⟨ne, hy⟩) (by simp), mul_zero]] at this
  refine (mul_eq_zero.1 this).resolve_right ?_
  rw [eval_prod]
  exact prod_ne_zero_iff.2 fun y hy => by simpa [sub_eq_zero] using (mem_erase.1 hy).1.symm

theorem algebraic_of_sums {T : Finset ℂ} {w : ℂ → ℂ} (h : ∀ m, ∃ r : ℚ, (r : ℂ) = ∑ z ∈ T, w z * z ^ m) {z : ℂ} (hz : z ∈ T) (ne : w z ≠ 0) : IsAlgebraic ℚ z := by
  choose u hu using h
  obtain ⟨l, hl⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have one : l 1 = 1 := by simpa using congr($hl 1)
  obtain ⟨P, monic, zero⟩ : ∃ P : ℂ[X], P.Monic ∧ ∀ y ∈ T, P.eval y = 0 :=
    ⟨∏ y ∈ T, (X - C y), monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _, fun y hy => by rw [eval_prod, prod_eq_zero hy (by simp)]⟩
  refine ⟨∑ k ∈ range (P.natDegree + 1), monomial k (l (P.coeff k)), fun e => ?_, ?_⟩
  · have := congr(($e).coeff P.natDegree)
    simp [coeff_monomial, monic.coeff_natDegree, one] at this
  refine (mul_eq_zero.1 (eq_zero_of_sums (T := T) (w := fun y => w y * aeval y (∑ k ∈ range (P.natDegree + 1), monomial k (l (P.coeff k)))) (fun m => ?_) hz)).resolve_left ne
  have swap (p : ℕ → ℂ) : ∑ y ∈ T, w y * (∑ k ∈ range (P.natDegree + 1), p k * y ^ k) * y ^ m = ∑ k ∈ range (P.natDegree + 1), (u (k + m) : ℂ) * p k := by
    simp only [hu, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have z0 : ∑ k ∈ range (P.natDegree + 1), u (k + m) • P.coeff k = 0 := by
    simp only [Rat.smul_def]
    rw [← swap]
    exact sum_eq_zero fun y hy => by rw [← eval_eq_sum_range, zero y hy]; simp
  have z1 := congr(((l $z0 : ℚ) : ℂ))
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at z1
  simp only [map_sum, aeval_monomial, eq_ratCast]
  rw [swap]
  exact_mod_cast z1

theorem algebraic {q : ℝ} (hq : 1 < q) {n : ℕ} {A : ℕ → Multiset ℂ} (size : ∀ j < n, ∀ z ∈ A j, ‖z‖ ^ 2 = q ^ j)
    (rat : ∀ m : ℕ, ∃ r : ℚ, (r : ℂ) = ∑ j ∈ range n, (-1) ^ j * ((A j).map (· ^ (m + 1))).sum) {j : ℕ} (hj : j < n) {z : ℂ} (hz : z ∈ A j) : IsAlgebraic ℚ z := by
  refine algebraic_of_sums (T := (range n).biUnion fun j => (A j).toFinset) (w := fun y => (∑ j ∈ range n, (-1) ^ j * ((A j).count y : ℂ)) * y)
    (fun m => (rat m).imp fun r e => e.trans ?_) (by simpa using ⟨j, hj, hz⟩) (mul_ne_zero ?_ ?_)
  rotate_right
  · simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_multiset_map_count, mul_sum]
    refine (sum_congr rfl fun y _ => by simp only [nsmul_eq_mul]; ring).trans (sum_subset (subset_biUnion_of_mem (fun j => (A j).toFinset) hi) fun y _ hy => ?_)
    simp [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 hy)]
  · rw [sum_eq_single_of_mem j (mem_range.2 hj) fun i hi ne => ?_]
    · simpa using hz
    · have : z ∉ A i := fun m => ne (pow_right_injective₀ (by linarith) hq.ne' ((size i (mem_range.1 hi) z m).symm.trans (size j hj z hz)))
      simp [Multiset.count_eq_zero.2 this]
  · rintro rfl
    have := size j hj 0 hz
    have p : 0 < q ^ j := by positivity
    simp at this; linarith

end GeneralLinearForms.Link.ST.Var
