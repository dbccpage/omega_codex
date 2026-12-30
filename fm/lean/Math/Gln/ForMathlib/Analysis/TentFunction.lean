import Mathlib

noncomputable section
namespace AnalyticNumberTheory
open scoped Classical

def tent (y : ℝ) : ℝ := max 0 (1 - |y|)

theorem tent_nonneg (y : ℝ) : 0 ≤ tent y := le_max_left _ _

theorem abs_lt_one_of_tent_ne_zero {y : ℝ} (h : tent y ≠ 0) : |y| < 1 := by
  by_contra h'
  exact h (max_eq_left (by linarith))

theorem lipschitzWith_tent : LipschitzWith 1 tent := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [tent, Real.dist_eq, NNReal.coe_one, one_mul]
  have h := abs_max_sub_max_le_max 0 (1 - |a|) 0 (1 - |b|)
  have h2 : |(1 - |a|) - (1 - |b|)| ≤ |a - b| := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_abs_sub_abs_le_abs_sub a b
  simp only [sub_self, abs_zero] at h
  exact h.trans (max_le (abs_nonneg _) h2)

theorem exists_finset_sum_tent_eq_one (y : ℝ) :
    ∃ S : Finset ℤ, (∀ k ∉ S, tent (k + y) = 0) ∧ ∑ k ∈ S, tent (k + y) = 1 := by
  refine ⟨{-⌊y⌋, -⌊y⌋ - 1}, fun k hk => ?_, ?_⟩
  · by_contra h
    have := abs_lt.mp (abs_lt_one_of_tent_ne_zero h)
    have h1 := Int.floor_le y
    have h2 := Int.lt_floor_add_one y
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h3 : ((k + ⌊y⌋ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h4 : ((-2 : ℤ) : ℝ) < ((k + ⌊y⌋ : ℤ) : ℝ) := by push_cast; linarith
    have h5 := Int.cast_lt.mp h3
    have h6 := Int.cast_lt.mp h4
    omega
  · have h1 := Int.floor_le y
    have h2 := Int.lt_floor_add_one y
    rw [Finset.sum_pair (by omega)]
    simp only [tent]
    push_cast
    rw [abs_of_nonneg (by linarith : 0 ≤ -(⌊y⌋ : ℝ) + y),
      abs_of_nonpos (by linarith : -(⌊y⌋ : ℝ) - 1 + y ≤ 0),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

theorem hasSum_prod_tent {ι : Type} [Fintype ι] (y : ι → ℝ) :
    HasSum (fun e : ι → ℤ => ∏ i, tent (e i + y i)) 1 := by
  choose S hS hS' using fun i => exists_finset_sum_tent_eq_one (y i)
  have h : HasSum (fun e : ι → ℤ => ∏ i, tent (e i + y i))
      (∑ e ∈ Fintype.piFinset S, ∏ i, tent (e i + y i)) := by
    refine hasSum_sum_of_ne_finset_zero fun e he => ?_
    simp only [Fintype.mem_piFinset, not_forall] at he
    obtain ⟨i, hi⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hS i (e i) hi)
  rwa [← Finset.prod_univ_sum S fun i k => tent (k + y i),
    Finset.prod_eq_one fun i _ => hS' i] at h

end AnalyticNumberTheory
