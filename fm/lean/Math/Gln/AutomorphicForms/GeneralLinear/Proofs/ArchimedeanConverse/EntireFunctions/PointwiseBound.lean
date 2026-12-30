import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.EntireFunctions.ZeroCount

open Filter Complex Set Metric Topology GeneralLinearForms.DirichletAnalysis
noncomputable section
namespace GeneralLinearForms.Proofs₂.EntireQuotientFiniteOrder

theorem expo (a M W R y q t : ℝ) (ha : 1 ≤ a) (hM : 0 ≤ M) (hW : 0 ≤ W) (hR0 : 0 ≤ R) (hR : R ≤ a * y)
    (hy : 1 ≤ y) (hq : y ^ 2 ≤ q) :
    t * q + 2 * R * (W * (1 + 2 * R)) + M + 2 * (M * (2 + 4 * R) + 1)
      ≤ (t + 6 * W * a ^ 2 + 5 * M + 8 * M * a + 2) * q := by
  have hu : 1 ≤ a * y := by nlinarith
  have h1 : R * (1 + 2 * R) ≤ 3 * (a * y) ^ 2 := by nlinarith
  have h2 : y ≤ y ^ 2 := by nlinarith
  have h3 : 1 ≤ q := by linarith
  have h4 : W * (R * (1 + 2 * R)) ≤ 3 * W * a ^ 2 * q := by
    calc W * (R * (1 + 2 * R)) ≤ W * (3 * (a * y) ^ 2) := mul_le_mul_of_nonneg_left h1 hW
      _ = 3 * W * a ^ 2 * y ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
  have h5 : M * R ≤ M * a * q := by
    calc M * R ≤ M * (a * y) := mul_le_mul_of_nonneg_left hR hM
      _ = M * a * y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans hq) (by positivity)
  have h6 : M ≤ M * q := le_mul_of_one_le_right hM h3
  nlinarith

theorem key2 (D E : ℂ → ℂ) (hD : Differentiable ℂ D) (hE : Differentiable ℂ E) (z₀ s₀ : ℂ)
    (R M W B : ℝ) (hR : 1 ≤ R) (hs : ‖s₀ - z₀‖ ≤ R) (hM : 0 ≤ M) (hW : 0 ≤ W) (hB0 : 0 ≤ B)
    (hDM : ∀ s, ‖D s‖ ≤ Real.exp (M * (1 + ‖s - z₀‖))) (hDz : Real.exp (-M) ≤ ‖D z₀‖)
    (hB : ∀ w ∈ sphere s₀ 1, ‖E w * D w‖ ≤ B)
    (hN : ∀ T : Finset ℂ, (∀ ρ ∈ T, ‖ρ - z₀‖ ≤ 2 * R) → ∑ ρ ∈ T, (Z D ρ : ℝ) ≤ W * (1 + 2 * R)) :
    ‖E s₀‖ ≤ B * Real.exp (2 * R * (W * (1 + 2 * R)) + M + 2 * (M * (2 + 4 * R) + 1)) := by
  have h0 : D z₀ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le hDz)
  have hK : 0 < M * (2 + 4 * R) + 1 := by positivity
  have hk := key D E hD hE z₀ s₀ h0 R (M * (2 + 4 * R) + 1) B (W * (1 + 2 * R)) hR hs hK (fun w hw => by
    calc ‖D w‖ ≤ Real.exp (M * (1 + 4 * R)) := by rw [← hw]; exact hDM w
      _ ≤ Real.exp (-M + (M * (2 + 4 * R) + 1)) := Real.exp_le_exp.2 (by nlinarith)
      _ = Real.exp (-M) * Real.exp (M * (2 + 4 * R) + 1) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hDz (Real.exp_pos _).le) hB hN
  have hp : (2 * R) ^ (W * (1 + 2 * R)) ≤ Real.exp (2 * R * (W * (1 + 2 * R))) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Real.log_le_self (by linarith)) (by positivity))
  have h1 : ‖E s₀‖ * Real.exp (-M + -(2 * (M * (2 + 4 * R) + 1))) ≤ B * Real.exp (2 * R * (W * (1 + 2 * R))) := by
    rw [Real.exp_add]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDz (Real.exp_pos _).le)
      (norm_nonneg _)).trans (hk.trans (mul_le_mul_of_nonneg_left hp hB0))
  calc ‖E s₀‖ = ‖E s₀‖ * Real.exp (-M + -(2 * (M * (2 + 4 * R) + 1))) * Real.exp (M + 2 * (M * (2 + 4 * R) + 1)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ B * Real.exp (2 * R * (W * (1 + 2 * R))) * Real.exp (M + 2 * (M * (2 + 4 * R) + 1)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

end GeneralLinearForms.Proofs₂.EntireQuotientFiniteOrder
