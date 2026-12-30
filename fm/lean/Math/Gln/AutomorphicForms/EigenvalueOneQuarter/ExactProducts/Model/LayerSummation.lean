import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Main

open ValuedModule RankModule MetricLattice Filter Topology MeasureTheory Discrete Gaussian
open scoped NNReal CatZeroCone

noncomputable section

namespace ExactProducts

theorem le_mul_integral_of_layers {T g : ℝ → ℝ} {k c h : ℝ} (anti : Antitone T)
    (nonneg : ∀ a, 0 ≤ T a) (le_one : ∀ a, T a ≤ 1) (int : Integrable fun a => Real.exp a * T a)
    (hh : 0 < h) (hk : 0 ≤ k)
    (layer : ∀ a, g a - g (a + h) ≤ k * Real.exp a * (T a - T (a + h)))
    (bot : Tendsto g atBot (𝓝 c)) (top : Tendsto g atTop (𝓝 0)) :
    c ≤ k * ∫ a, Real.exp a * T a := by
  have ii (a b : ℝ) : IntervalIntegrable (fun s => Real.exp s * T s) volume a b :=
    int.intervalIntegrable
  have one (a : ℝ) : g a - k * (Real.exp a * T a) ≤ g (a + h) - k * (Real.exp (a + h) * T (a + h)) +
      k * ∫ s in a..a + h, Real.exp s * T s := by
    have lower : (Real.exp (a + h) - Real.exp a) * T (a + h) ≤
        ∫ s in a..a + h, Real.exp s * T s := by
      rw [← integral_exp, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((Real.continuous_exp.mul continuous_const).intervalIntegrable _ _) (ii _ _) fun s hs => ?_
      exact mul_le_mul_of_nonneg_left (anti hs.2) (Real.exp_pos s).le
    nlinarith [layer a, mul_le_mul_of_nonneg_left lower hk]
  have many (a : ℝ) (n : ℕ) : g a - k * (Real.exp a * T a) ≤ g (a + n * h) -
      k * (Real.exp (a + n * h) * T (a + n * h)) + k * ∫ s in a..a + n * h, Real.exp s * T s := by
    induction n with
    | zero => simp
    | succ n ih =>
      have next : a + ((n + 1 : ℕ) : ℝ) * h = a + n * h + h := by push_cast; ring
      rw [next, ← intervalIntegral.integral_add_adjacent_intervals (ii a (a + n * h)) (ii _ _),
        mul_add]
      linarith [one (a + n * h)]
  have bound (n : ℕ) : g (-(n * h)) - k * Real.exp (-(n * h)) ≤
      g (n * h) + k * ∫ a, Real.exp a * T a := by
    have ends : -(n * h) + ((2 * n : ℕ) : ℝ) * h = n * h := by push_cast; ring
    have sum := many (-(n * h)) (2 * n)
    rw [ends] at sum
    have pos : (0 : ℝ) ≤ n * h := by positivity
    have whole : ∫ s in -(n * h)..n * h, Real.exp s * T s ≤ ∫ a, Real.exp a * T a := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral int
        (.of_forall fun s => mul_nonneg (Real.exp_pos s).le (nonneg s))
    have low : k * (Real.exp (-(n * h)) * T (-(n * h))) ≤ k * Real.exp (-(n * h)) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le (le_one _)) hk
    have high : 0 ≤ k * (Real.exp (n * h) * T (n * h)) :=
      mul_nonneg hk (mul_nonneg (Real.exp_pos _).le (nonneg _))
    linarith [mul_le_mul_of_nonneg_left whole hk]
  have up : Tendsto (fun n : ℕ => n * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have down : Tendsto (fun n : ℕ => -(n * h)) atTop atBot := tendsto_neg_atTop_atBot.comp up
  have limit := le_of_tendsto_of_tendsto'
    ((bot.comp down).sub ((Real.tendsto_exp_atBot.comp down).const_mul k))
    ((top.comp up).add_const (k * ∫ a, Real.exp a * T a)) bound
  simpa using limit

end ExactProducts
