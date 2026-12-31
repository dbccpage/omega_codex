import Gln.AutomorphicForms.GeneralLinear.Proofs.DirichletAnalysis.InverseGammaHalfPlane

open Filter Complex Set Metric
open scoped NNReal ENNReal Topology Real

noncomputable section
namespace GeneralLinearForms.Proofs₂.InverseGammaBound₂

theorem ball_bd : ∃ B : ℝ, ∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖(Gamma z)⁻¹‖ ≤ B :=
  (isCompact_closedBall (1 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    differentiable_one_div_Gamma.continuous.continuousOn

theorem ind (K B0 : ℝ) (hK : 0 ≤ K) (hB0 : 1 ≤ B0)
    (hl : ∀ z : ℂ, z.re ≤ 1 / 2 → ‖(Gamma z)⁻¹‖ ≤ B0 * Real.exp (K * (1 + ‖z‖) ^ 2))
    (hb : ∀ z ∈ closedBall (1 : ℂ) (1 / 2), ‖(Gamma z)⁻¹‖ ≤ B0) :
    ∀ n : ℕ, ∀ z : ℂ, z.re ≤ n + 1 / 2 →
      ‖(Gamma z)⁻¹‖ ≤ 2 ^ n * B0 * Real.exp (K * (1 + ‖z‖ + n) ^ 2) := by
  intro n
  induction n with
  | zero => intro z hz; simpa using hl z (by simpa using hz)
  | succ n ih =>
    intro z hz
    have hx : 0 ≤ ‖z‖ := norm_nonneg z
    have mono : 2 ^ n * B0 * Real.exp (K * (1 + ‖z‖ + n) ^ 2) ≤
        2 ^ (n + 1) * B0 * Real.exp (K * (1 + ‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2) := by
      have a1 : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      have a3 : K * (1 + ‖z‖ + n) ^ 2 ≤ K * (1 + ‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hK; push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hB : 0 ≤ B0 := by linarith
      calc _ ≤ 2 ^ (n + 1) * B0 * Real.exp (K * (1 + ‖z‖ + n) ^ 2) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a3) (by positivity)
    by_cases h1 : z.re ≤ n + 1 / 2
    · exact (ih z h1).trans mono
    by_cases h2 : z ∈ closedBall (1 : ℂ) (1 / 2)
    · refine (hb z h2).trans ?_
      have e1 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
      have e2 : (1 : ℝ) ≤ Real.exp (K * (1 + ‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2) :=
        Real.one_le_exp (by positivity)
      calc B0 = 1 * B0 * 1 := by ring
        _ ≤ _ := by gcongr
    · have hd : 1 / 2 < ‖z - 1‖ := by
        rw [mem_closedBall, dist_eq_norm, not_le] at h2; exact h2
      have hz1 : z - 1 ≠ 0 := by intro h; rw [h, norm_zero] at hd; linarith
      have hrec : Gamma z = (z - 1) * Gamma (z - 1) := by
        have := Gamma_add_one (z - 1) hz1; rwa [sub_add_cancel] at this
      have hre : (z - 1).re ≤ n + 1 / 2 := by
        simp only [sub_re, one_re]; push_cast at hz; linarith
      have hih := ih (z - 1) hre
      rw [hrec, mul_inv, norm_mul, norm_inv]
      have hinv : ‖z - 1‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hzn : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z 1
      calc ‖z - 1‖⁻¹ * ‖(Gamma (z - 1))⁻¹‖
          ≤ 2 * (2 ^ n * B0 * Real.exp (K * (1 + ‖z - 1‖ + n) ^ 2)) := by gcongr
        _ ≤ 2 * (2 ^ n * B0 * Real.exp (K * (1 + ‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2)) := by
          have a3 : K * (1 + ‖z - 1‖ + n) ^ 2 ≤ K * (1 + ‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ hK; push_cast; nlinarith [norm_nonneg (z - 1), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          have hB : 0 ≤ B0 := by linarith
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a3) (by positivity)) (by norm_num)
        _ = _ := by ring

theorem glob (K B0 : ℝ) (hK : 0 ≤ K) (hB0 : 1 ≤ B0)
    (h : ∀ n : ℕ, ∀ z : ℂ, z.re ≤ n + 1 / 2 →
      ‖(Gamma z)⁻¹‖ ≤ 2 ^ n * B0 * Real.exp (K * (1 + ‖z‖ + n) ^ 2)) :
    ∀ z : ℂ, ‖(Gamma z)⁻¹‖ ≤ Real.exp ((1 + Real.log B0 + 4 * K) * (1 + ‖z‖) ^ 2) := by
  intro z
  have hx : 0 ≤ ‖z‖ := norm_nonneg z
  set n := ⌈‖z‖⌉₊ with hn
  have hn1 : ‖z‖ ≤ n := Nat.le_ceil _
  have hn2 : (n : ℝ) < ‖z‖ + 1 := Nat.ceil_lt_add_one hx
  have hz := h n z (by linarith [re_le_norm z])
  have hL : 0 ≤ Real.log B0 := Real.log_nonneg hB0
  have p2 : (2 : ℝ) ^ n ≤ Real.exp n := by
    calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := by
          gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
  have pB : B0 = Real.exp (Real.log B0) := (Real.exp_log (by linarith)).symm
  refine hz.trans ?_
  calc 2 ^ n * B0 * Real.exp (K * (1 + ‖z‖ + n) ^ 2)
      ≤ Real.exp n * Real.exp (Real.log B0) * Real.exp (K * (1 + ‖z‖ + n) ^ 2) := by
        rw [← pB]; gcongr
    _ = Real.exp (n + Real.log B0 + K * (1 + ‖z‖ + n) ^ 2) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have u1 : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by nlinarith
        have u2 : (1 + ‖z‖ + n) ^ 2 ≤ 4 * (1 + ‖z‖) ^ 2 := by nlinarith
        have u3 : Real.log B0 ≤ Real.log B0 * (1 + ‖z‖) ^ 2 := by nlinarith
        nlinarith

end GeneralLinearForms.Proofs₂.InverseGammaBound₂
