import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Main

open ValuedModule RankModule MetricLattice Filter Topology MeasureTheory Discrete Gaussian
open scoped NNReal CatZeroCone

noncomputable section

namespace ExactProducts

theorem abs_exp_sub_one_sub_le (u : ℝ) : |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  have lower := Real.add_one_le_exp u
  have upper : Real.exp u - 1 ≤ u * Real.exp u := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  rw [abs_of_nonneg (by linarith)]
  rcases le_total 0 u with pos | neg
  · rw [abs_of_nonneg pos]
    nlinarith [mul_le_mul_of_nonneg_left upper pos]
  · have one : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg u)
    nlinarith [mul_le_mul_of_nonneg_left one (sq_nonneg u),
      mul_le_mul_of_nonneg_left lower (neg_nonneg.2 neg)]

theorem one_add_sq_sq_le (a : ℝ) : (1 + a ^ 2) ^ 2 ≤ 401 * Real.exp (|a| / 2) := by
  have nonneg : 0 ≤ |a| / 2 := by positivity
  have two := Real.pow_div_factorial_le_exp _ nonneg 2
  have four := Real.pow_div_factorial_le_exp _ nonneg 4
  have one : 1 ≤ Real.exp (|a| / 2) := Real.one_le_exp nonneg
  rw [← sq_abs a]
  norm_num [Nat.factorial, -sq_abs] at two four
  nlinarith

theorem exists_integral_exp_sub_one_mul_le {l : ℝ → ℝ} {D : ℝ} (meas : AEStronglyMeasurable l)
    (sign : ∀ a, 0 ≤ a * l a) (tails : ∀ a, |l a| ≤ Real.exp (D - |a|)) :
    ∃ D' : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      Integrable (fun a => (Real.exp (ε * a) - 1) * l a) ∧
        ∫ a, (Real.exp (ε * a) - 1) * l a ≤ ε * (∫ a, a * l a) + D' * ε ^ 2 := by
  let g (a : ℝ) := 401 * Real.exp D * (1 + a ^ 2)⁻¹
  have hg : Integrable g := integrable_inv_one_add_sq.const_mul _
  have bound (a : ℝ) : (1 + a ^ 2) * Real.exp (|a| / 2) * |l a| ≤ g a := by
    have pos : 0 < 1 + a ^ 2 := by positivity
    have split : Real.exp (|a| / 2) * (Real.exp (|a| / 2) * Real.exp (D - |a|)) = Real.exp D := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simp only [g]
    rw [le_mul_inv_iff₀ pos]
    calc _ = (1 + a ^ 2) ^ 2 * (Real.exp (|a| / 2) * |l a|) := by ring
      _ ≤ 401 * Real.exp (|a| / 2) * (Real.exp (|a| / 2) * Real.exp (D - |a|)) := by
          gcongr
          exacts [one_add_sq_sq_le a, tails a]
      _ = _ := by rw [mul_assoc, split]
  have first : Integrable fun a => a * l a := by
    refine hg.mono' (aestronglyMeasurable_id.mul meas) (.of_forall fun a => ?_)
    have one : 1 ≤ Real.exp (|a| / 2) := Real.one_le_exp (by positivity)
    have le : |a| ≤ 1 + a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a, sq_nonneg (|a| - 1)]
    rw [Real.norm_of_nonneg (sign a)]
    refine (le_abs_self _).trans (.trans ?_ (bound a))
    rw [abs_mul]
    gcongr
    exact le.trans (le_mul_of_one_le_right (by positivity) one)
  refine ⟨∫ a, g a, fun ε pos small => ?_⟩
  let r (a : ℝ) := (Real.exp (ε * a) - 1 - ε * a) * l a
  have near (a : ℝ) : |r a| ≤ ε ^ 2 * g a := by
    have le : |ε * a| ≤ |a| / 2 := by
      rw [abs_mul, abs_of_pos pos]
      nlinarith [abs_nonneg a]
    calc _ = |Real.exp (ε * a) - 1 - ε * a| * |l a| := abs_mul ..
      _ ≤ (ε * a) ^ 2 * Real.exp |ε * a| * |l a| := by
          gcongr
          exact abs_exp_sub_one_sub_le _
      _ = ε ^ 2 * (a ^ 2 * Real.exp |ε * a| * |l a|) := by ring
      _ ≤ ε ^ 2 * ((1 + a ^ 2) * Real.exp (|a| / 2) * |l a|) := by
          gcongr
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (bound a) (sq_nonneg ε)
  have rest : Integrable r := (hg.const_mul _).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul meas) (.of_forall near)
  have sum : (fun a => (Real.exp (ε * a) - 1) * l a) = fun a => ε * (a * l a) + r a := by
    funext a
    simp only [r]
    ring
  rw [sum]
  refine ⟨(first.const_mul ε).add rest, ?_⟩
  have le := integral_mono rest (hg.const_mul (ε ^ 2)) fun a => (le_abs_self _).trans (near a)
  rw [integral_const_mul] at le
  rw [integral_add (first.const_mul ε) rest, integral_const_mul]
  linarith

end ExactProducts
