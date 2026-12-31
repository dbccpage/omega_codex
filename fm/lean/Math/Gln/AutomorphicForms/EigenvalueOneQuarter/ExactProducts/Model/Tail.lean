import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Model.IndependentSums
import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Model.Moment

open ValuedModule RankModule MetricLattice Filter Topology MeasureTheory Discrete Gaussian
open scoped NNReal CatZeroCone

noncomputable section

namespace ExactProducts

namespace PreModel

open PartitionProfile

variable {K : Type} [Field K] {G : PreModel K}

theorem Independent.val_step_le (indep : G.Independent) (ξ : Site →₀ ℝ) (r : ℝ) :
    val ((G.filtration (ofCoeffs ξ)).step r) ≤
      Real.exp (‖G.filtration (ofCoeffs ξ)‖ ^ 2 / 2 + 2 - r) := by
  obtain ⟨C, tails⟩ := G.exists_tail_le (ofCoeffs ξ)
  obtain ⟨D, moment⟩ := exists_integral_exp_le G.val_top _ tails (G.mean_eq_zero ξ)
  obtain ⟨m, hm⟩ := exists_nat_ge (max 2 D)
  have two : (2 : ℝ) ≤ m := le_of_max_le_left hm
  have big : D ≤ m := le_of_max_le_right hm
  have pos : (0 : ℝ) < m := by linarith
  have pos' : (0 : ℝ≥0) < m := by exact_mod_cast pos
  have two' : (2 : ℝ≥0) ≤ m := by exact_mod_cast two
  obtain ⟨int, le⟩ := moment (m : ℝ≥0)⁻¹ (inv_pos.2 pos')
    (by rw [one_div]; exact inv_anti₀ two_pos two')
  rw [← G.filtration_nnreal_smul, ← ofCoeffs_smul] at int le
  have power := indep.val_step_sqrt_le _ int (h := ((m : ℝ) ^ 2)⁻¹) (by positivity) (m ^ 2) r
  have root : NNReal.sqrt ((m ^ 2 : ℕ) : ℝ≥0) • ofCoeffs ((m : ℝ≥0)⁻¹ • ξ) = ofCoeffs ξ := by
    rw [Nat.cast_pow, NNReal.sqrt_sq, ofCoeffs_smul, smul_smul, mul_inv_cancel₀ pos'.ne', one_smul]
  rw [root] at power
  refine power.trans ?_
  generalize ‖G.filtration (ofCoeffs ξ)‖ ^ 2 = s at le ⊢
  have nonneg : 0 ≤ ∫ a, Real.exp a * val ((G.filtration (ofCoeffs ((m : ℝ≥0)⁻¹ • ξ))).step a) :=
    integral_nonneg fun a => mul_nonneg (Real.exp_nonneg _) (CompleteMetricLattice.val_nonneg _)
  generalize (∫ a, Real.exp a * val ((G.filtration (ofCoeffs ((m : ℝ≥0)⁻¹ • ξ))).step a)) = I
    at le nonneg ⊢
  rw [NNReal.coe_inv, NNReal.coe_natCast] at le
  have small : I ≤ Real.exp ((m : ℝ)⁻¹ ^ 2 * s / 2 + D * (m : ℝ)⁻¹ ^ 3) :=
    le.trans (by linarith [Real.add_one_le_exp ((m : ℝ)⁻¹ ^ 2 * s / 2 + D * (m : ℝ)⁻¹ ^ 3)])
  have ratio : D / m ≤ 1 := (div_le_one pos).2 big
  calc _ ≤ (Real.exp ((m : ℝ) ^ 2)⁻¹ *
        Real.exp ((m : ℝ)⁻¹ ^ 2 * s / 2 + D * (m : ℝ)⁻¹ ^ 3)) ^ m ^ 2 * Real.exp (-r) := by gcongr
    _ = Real.exp (1 + s / 2 + D / m - r) := by
        rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        field_simp
        ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem Independent.tail_le (indep : G.Independent) (x r) :
    |layerCakeIntegrand val (G.filtration x).step r| ≤
      Real.exp (‖G.filtration x‖ ^ 2 / 2 + 2 - |r|) := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  have moved : g • ofCoeffs ξ = Symmetry.ofLocalPerm g • ofCoeffs ξ := rfl
  rw [moved, G.norm_smul_eq, abs_layerCakeIntegrand_val]
  split_ifs with nonpos
  · rw [relVal_of_ge le_top, G.val_top, G.val_step_smul, abs_of_nonpos nonpos, ← G.norm_neg_eq]
    exact (G.one_sub_val_step_le ξ r).trans (indep.val_step_le (-ξ) (-r))
  · rw [relVal_of_ge bot_le, CompleteMetricLattice.val_bot, sub_zero, G.val_step_smul,
      abs_of_pos (not_le.1 nonpos)]
    exact indep.val_step_le ξ r

end PreModel

end ExactProducts
