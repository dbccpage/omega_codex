import Mathlib
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6eB
variable {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S]

def DividedDifferenceCoeff (u : ℤ → S) (x : S) (k : ℤ) : S := if k < 0 then 0 else ∑' n : ℕ, u (k + 1 + n) * x ^ n

theorem tendsto_shifted_mul_pow_cofinite_zero {u : ℤ → S} (hu : ∀ n, ‖u n‖ ≤ 1) {x : S} (hx : ‖x‖ < 1) (k : ℤ) :
    Tendsto (fun n : ℕ => u (k + 1 + n) * x ^ n) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hu _)

theorem summable_shift_mul_pow_of_norm_lt_one {u : ℤ → S} (hu : ∀ n, ‖u n‖ ≤ 1) {x : S} (hx : ‖x‖ < 1) (k : ℤ) :
    Summable (fun n : ℕ => u (k + 1 + n) * x ^ n) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_shifted_mul_pow_cofinite_zero hu hx k)

theorem norm_dividedDifferenceCoeff_le_one {u : ℤ → S} (hu : ∀ n, ‖u n‖ ≤ 1) {x : S} (hx : ‖x‖ < 1) (k : ℤ) : ‖DividedDifferenceCoeff u x k‖ ≤ 1 := by
  unfold DividedDifferenceCoeff
  split_ifs
  · simp
  · refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one (fun n => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (hu _) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hx.le)

theorem dividedDifferenceCoeff_of_neg (u : ℤ → S) (x : S) {k : ℤ} (hk : k < 0) : DividedDifferenceCoeff u x k = 0 := by
  unfold DividedDifferenceCoeff; rw [if_pos hk]

theorem dividedDifferenceCoeff_recurrence {u : ℤ → S} (hu : ∀ n, ‖u n‖ ≤ 1) {x : S} (hx : ‖x‖ < 1) {k : ℤ} (hk : 0 ≤ k) :
    DividedDifferenceCoeff u x k = u (k + 1) + x * DividedDifferenceCoeff u x (k + 1) := by
  have hk1 : ¬ (k + 1 < 0) := by omega
  have hk0 : ¬ (k < 0) := by omega
  unfold DividedDifferenceCoeff
  rw [if_neg hk0, if_neg hk1, (summable_shift_mul_pow_of_norm_lt_one hu hx k).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr (fun n => ?_)
    have : k + 1 + ((n + 1 : ℕ) : ℤ) = k + 1 + 1 + (n : ℤ) := by push_cast; ring
    rw [this, pow_succ]; ring

theorem tsum_eq_add_mul_dividedDifferenceCoeff {u : ℤ → S} (hu : ∀ n, ‖u n‖ ≤ 1) {x : S} (hx : ‖x‖ < 1) :
    ∑' n : ℕ, u n * x ^ n = u 0 + x * DividedDifferenceCoeff u x 0 := by
  have hs : Summable (fun n : ℕ => u n * x ^ n) := by
    have := summable_shift_mul_pow_of_norm_lt_one hu hx (-1)
    simpa using this
  unfold DividedDifferenceCoeff
  rw [if_neg (lt_irrefl 0), hs.tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr (fun n => ?_)
    have : (((n + 1 : ℕ) : ℤ)) = 0 + 1 + (n : ℤ) := by push_cast; ring
    rw [this, pow_succ]; ring

theorem norm_dividedDifferenceCoeff_sub_le_max {u : ℤ → S} (hu : ∀ n, ‖u n‖ ≤ 1) {x y : S} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (k : ℤ) :
    ‖DividedDifferenceCoeff u x k - DividedDifferenceCoeff u y k‖ ≤ max ‖x‖ ‖y‖ := by
  unfold DividedDifferenceCoeff
  split_ifs
  · simp only [sub_self, norm_zero]; exact le_max_of_le_left (norm_nonneg x)
  · rw [← (summable_shift_mul_pow_of_norm_lt_one hu hx k).tsum_sub (summable_shift_mul_pow_of_norm_lt_one hu hy k)]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (le_max_of_le_left (norm_nonneg x)) (fun n => ?_)
    rw [← mul_sub, norm_mul]
    calc ‖u (k + 1 + n)‖ * ‖x ^ n - y ^ n‖ ≤ ‖x ^ n - y ^ n‖ := mul_le_of_le_one_left (norm_nonneg _) (hu _)
      _ ≤ max ‖x‖ ‖y‖ := by
        rcases n with _ | n
        · simp only [pow_zero, sub_self, norm_zero]; exact le_max_of_le_left (norm_nonneg x)
        · rw [sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
          · rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) hx.le (Nat.succ_ne_zero n)
          · rw [norm_neg, norm_pow]; exact pow_le_of_le_one (norm_nonneg _) hy.le (Nat.succ_ne_zero n)

end O6eB
end PadicSections.G.LocalCurveModels
