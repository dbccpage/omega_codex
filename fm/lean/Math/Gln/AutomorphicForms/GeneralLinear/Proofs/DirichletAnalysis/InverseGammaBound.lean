import Gln.AutomorphicForms.GeneralLinear.Proofs.DirichletAnalysis.InverseGammaGlobal

open Filter Complex Set Metric
open scoped NNReal ENNReal Topology Real

noncomputable section
namespace GeneralLinearForms.Proofs₂.InverseGammaBound₂

theorem main : GeneralLinearForms.DirichletAnalysis.GammaRealUpperBound → GeneralLinearForms.DirichletAnalysis.GammaRealInverseBound := by
  rintro ⟨C0, h⟩
  obtain ⟨B, hB⟩ := ball_bd
  have hK : 0 ≤ 9 * max C0 0 + 3 + π := by
    have := le_max_right C0 0; have := Real.pi_pos; linarith
  have hB0 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  have hl : ∀ z : ℂ, z.re ≤ 1 / 2 →
      ‖(Gamma z)⁻¹‖ ≤ max 1 B * Real.exp ((9 * max C0 0 + 3 + π) * (1 + ‖z‖) ^ 2) :=
    fun z hz => (left C0 h z hz).trans (le_mul_of_one_le_left (Real.exp_pos _).le hB0)
  have hb' : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖(Gamma z)⁻¹‖ ≤ max 1 B :=
    fun z hz => (hB z hz).trans (le_max_right _ _)
  have hg := glob _ _ hK hB0 (ind _ _ hK hB0 hl hb')
  set C1 := 1 + Real.log (max 1 B) + 4 * (9 * max C0 0 + 3 + π) with hC1d
  have hC1 : 0 ≤ C1 := by
    have := Real.log_nonneg hB0; rw [hC1d]; linarith
  refine ⟨C1 + 3, fun s => ?_⟩
  have e : (Gammaℝ s)⁻¹ = ((π : ℂ) ^ (-s / 2))⁻¹ * (Gamma (s / 2))⁻¹ := by
    rw [Gammaℝ, mul_inv]
  rw [e, norm_mul, norm_inv, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hs : 0 ≤ ‖s‖ := norm_nonneg s
  have q1 : (π ^ (-s / 2).re)⁻¹ ≤ Real.exp (3 * ‖s‖) := by
    rw [← Real.rpow_neg Real.pi_pos.le, Real.rpow_def_of_pos Real.pi_pos]
    apply Real.exp_le_exp.mpr
    have hre : -(-s / 2).re = s.re / 2 := by simp; ring
    rw [hre]
    have l1 : Real.log π ≤ 3 := by
      have := Real.log_le_sub_one_of_pos Real.pi_pos; linarith [Real.pi_lt_four]
    have l0 : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have a1 := abs_re_le_norm s
    nlinarith [neg_abs_le s.re, le_abs_self s.re]
  have hs2 : ‖s / 2‖ = ‖s‖ / 2 := by simp
  have q2 : ‖(Gamma (s / 2))⁻¹‖ ≤ Real.exp (C1 * (1 + ‖s‖) ^ 2) := by
    refine (hg (s / 2)).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hC1))
    rw [hs2]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc (π ^ (-s / 2).re)⁻¹ * ‖(Gamma (s / 2))⁻¹‖
      ≤ Real.exp (3 * ‖s‖) * Real.exp (C1 * (1 + ‖s‖) ^ 2) :=
        mul_le_mul q1 q2 (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (3 * ‖s‖ + C1 * (1 + ‖s‖) ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((C1 + 3) * (1 + ‖s‖) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)

end GeneralLinearForms.Proofs₂.InverseGammaBound₂
