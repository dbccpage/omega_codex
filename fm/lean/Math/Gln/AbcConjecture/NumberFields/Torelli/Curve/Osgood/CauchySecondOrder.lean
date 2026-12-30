import Mathlib

noncomputable section
namespace AbcNumberFields.Torelli.CauchySecondOrder
open Complex Set Metric
open scoped Real

theorem norm_sub_sub_smul_deriv_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {g : ℂ → F} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (closedBall (0 : ℂ) R)) (hM : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ M)
    {t : ℂ} (ht : ‖t‖ ≤ R / 2) :
    ‖g t - g 0 - t • deriv g 0‖ ≤ 4 * M * ‖t‖ ^ 2 / R ^ 2 := by
  have htR : t ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right]; linarith
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hM0 : 0 ≤ M := by
    have hs : ((R : ℂ)) ∈ sphere (0 : ℂ) R := by
      simp [abs_of_pos hR]
    exact (norm_nonneg _).trans (hM _ hs)
  have hcont : ContinuousOn g (sphere (0 : ℂ) R) :=
    hg.continuousOn.mono sphere_subset_closedBall
  have hs0 : ∀ s ∈ sphere (0 : ℂ) R, s ≠ 0 := by
    intro s hs h; subst h; simp at hs; linarith
  have hst : ∀ s ∈ sphere (0 : ℂ) R, s - t ≠ 0 := by
    intro s hs h
    have : s = t := sub_eq_zero.mp h
    subst this
    rw [mem_sphere, dist_zero_right] at hs; linarith
  have hA := hg.circleIntegral_sub_inv_smul htR
  have hB := hg.circleIntegral_sub_inv_smul h0R
  have hC := hg.deriv_eq_smul_circleIntegral hR
  have iA : CircleIntegrable (fun s => (s - t)⁻¹ • g s) 0 R :=
    (ContinuousOn.smul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) hst)
      hcont).circleIntegrable hR.le
  have iB : CircleIntegrable (fun s => (s - 0)⁻¹ • g s) 0 R :=
    (ContinuousOn.smul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
      (fun s hs => by simpa using hs0 s hs)) hcont).circleIntegrable hR.le
  have iC : CircleIntegrable (fun s => t • ((1 / (s - 0) ^ 2) • g s)) 0 R :=
    (ContinuousOn.smul continuousOn_const (ContinuousOn.smul (ContinuousOn.div continuousOn_const
      ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun s hs => by simpa using hs0 s hs)) hcont)).circleIntegrable hR.le
  set k : ℂ → F := fun s => (t ^ 2 / (s ^ 2 * (s - t))) • g s with hk
  have hkeq : (∮ s in C(0, R), k s) = (2 * π * I : ℂ) • (g t - g 0 - t • deriv g 0) := by
    have heq : EqOn k (fun s => ((s - t)⁻¹ • g s - (s - 0)⁻¹ • g s) - t • ((1 / (s - 0) ^ 2) • g s))
        (sphere (0 : ℂ) R) := by
      intro s hs
      have h1 := hs0 s hs
      have h2 := hst s hs
      simp only [hk, sub_zero, smul_smul, ← sub_smul]
      congr 1
      field_simp
      ring
    have e1 := circleIntegral.integral_sub (iA.sub iB) iC
    have e2 := circleIntegral.integral_sub iA iB
    simp only [Pi.sub_apply] at e1 e2
    rw [circleIntegral.integral_congr hR.le heq, e1, e2, circleIntegral.integral_smul, hA, hB, hC]
    simp only [smul_sub, smul_comm t ((2 * π * I : ℂ))]
  have hgt : g t - g 0 - t • deriv g 0 = (2 * π * I : ℂ)⁻¹ • ∮ s in C(0, R), k s := by
    rw [hkeq, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]
  have hbound : ∀ s ∈ sphere (0 : ℂ) R, ‖k s‖ ≤ 2 * M * ‖t‖ ^ 2 / R ^ 3 := by
    intro s hs
    have hsn : ‖s‖ = R := by simpa using hs
    have hdist : R / 2 ≤ ‖s - t‖ := by
      have := norm_sub_norm_le s t
      linarith
    have hpos : 0 < ‖s - t‖ := by linarith
    rw [hk, norm_smul, norm_div, norm_mul, norm_pow, norm_pow, hsn]
    calc ‖t‖ ^ 2 / (R ^ 2 * ‖s - t‖) * ‖g s‖ ≤ ‖t‖ ^ 2 / (R ^ 2 * (R / 2)) * M := by
          gcongr
          exact hM s hs
      _ = 2 * M * ‖t‖ ^ 2 / R ^ 3 := by field_simp
  rw [hgt]
  calc ‖(2 * π * I : ℂ)⁻¹ • ∮ s in C(0, R), k s‖ ≤ R * (2 * M * ‖t‖ ^ 2 / R ^ 3) :=
        circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbound
    _ = 2 * M * ‖t‖ ^ 2 / R ^ 2 := by field_simp
    _ ≤ 4 * M * ‖t‖ ^ 2 / R ^ 2 := by gcongr; linarith

end AbcNumberFields.Torelli.CauchySecondOrder
