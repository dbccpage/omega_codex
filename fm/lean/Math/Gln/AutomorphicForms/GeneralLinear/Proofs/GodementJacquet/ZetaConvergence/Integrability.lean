import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.SizeFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.ExtensionByZero

open Matrix MeasureTheory

namespace GeneralLinearForms.GodementJacquet.ZetaIntegrability

theorem main : GeneralLinearForms.GodementJacquet.St_lin → GeneralLinearForms.GodementJacquet.ZetaIntegrandIntegrable := by
  intro _ K _ _ _ _ μ Kp Ts hL n r
  refine ⟨fun f hf => measurable_ex0 f hf, r, fun σ hσ Ψ hΨm hΨd => ?_⟩
  have := hL.haar
  obtain ⟨N, hN⟩ := hL.int
  set m := ⌈σ - r⌉₊ with hm
  set L := (n + 1) * r + n * m with hL'
  obtain ⟨C, hC⟩ := hΨd (L + n * n * N)
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  set B : ℝ := (1 + 2 * n ^ 2) * n.factorial with hB
  set K0 : ℝ := B ^ r * (1 + n.factorial) ^ m with hK0
  have hB0 : 0 ≤ B := by positivity
  have hK00 : 0 ≤ K0 := by positivity
  have hg : Integrable (fun x : Mx n K => K0 * C * ∏ a, ∏ b, ((1 + ‖x a b‖) ^ N)⁻¹) (muM μ n n) := by
    apply Integrable.const_mul
    unfold muM
    exact Integrable.fintype_prod (f := fun _ (y : Fin n → K) => ∏ b, ((1 + ‖y b‖) ^ N)⁻¹)
      (fun _ => Integrable.fintype_prod (f := fun _ (t : K) => ((1 + ‖t‖) ^ N)⁻¹) (fun _ => hN))
  have hmeas : AEStronglyMeasurable (fun x : Mx n K => ex0 (fun y => ((sz y : ℝ) : ℂ) ^ r) x * Ψ x *
      ((Real.exp (σ * Real.log ‖(of x).det‖) : ℝ) : ℂ)) (muM μ n n) := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul (Measurable.mul (measurable_ex0 _ (cont_sz r)) hΨm)
    exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Real.measurable_log.comp cont_det.norm.measurable)))
  refine hg.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  have hprod0 : 0 ≤ ∏ a, ∏ b, ((1 + ‖x a b‖) ^ N)⁻¹ := by positivity
  by_cases hu : IsUnit (of x)
  swap
  · have : ex0 (fun y => ((sz y : ℝ) : ℂ) ^ r) x = 0 := dif_neg hu
    rw [this, zero_mul, zero_mul, norm_zero]
    positivity
  have hex : ex0 (fun y => ((sz y : ℝ) : ℂ) ^ r) x = ((sz hu.unit : ℝ) : ℂ) ^ r := dif_pos hu
  rw [hex]
  have hd : (of x).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  set D := ‖(of x).det‖ with hDdef
  have hD : 0 < D := norm_pos_iff.mpr hd
  set X := 1 + ‖x‖ with hX
  have X1 : 1 ≤ X := by linarith [norm_nonneg x]
  set S := sz hu.unit with hS
  have hS0 : 0 ≤ S := by
    rw [hS, sz_eq x hu]; positivity
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hS0,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : Real.exp (σ * Real.log D) = D ^ σ := by rw [Real.rpow_def_of_pos hD, mul_comm]
  have h2 : D ^ σ = D ^ (σ - r) * D ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hD]; ring_nf
  have hσr : (0 : ℝ) ≤ σ - r := by linarith [hσ]
  have h3 : D ^ (σ - r) ≤ ((1 + n.factorial) * X ^ n) ^ m := by
    calc D ^ (σ - r) ≤ (1 + D) ^ (σ - r) := Real.rpow_le_rpow hD.le (by linarith) hσr
      _ ≤ (1 + D) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
      _ = (1 + D) ^ m := Real.rpow_natCast _ _
      _ ≤ ((1 + n.factorial) * X ^ n) ^ m := by
        apply pow_le_pow_left₀ (by linarith)
        have := det_le' x
        have : 1 ≤ X ^ n := one_le_pow₀ X1
        nlinarith
  have h4 : (D * S) ^ r ≤ (B * X ^ (n + 1)) ^ r :=
    pow_le_pow_left₀ (by positivity) (szD x hu) r
  have h5 : S ^ r * Real.exp (σ * Real.log D) ≤ K0 * X ^ L := by
    rw [h1, h2]
    calc S ^ r * (D ^ (σ - r) * D ^ r) = (D * S) ^ r * D ^ (σ - r) := by ring
      _ ≤ (B * X ^ (n + 1)) ^ r * ((1 + n.factorial) * X ^ n) ^ m :=
        mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = K0 * X ^ L := by
        have e1 : ((1 + (n.factorial : ℝ)) * X ^ n) ^ m = (1 + (n.factorial : ℝ)) ^ m * X ^ (n * m) := by
          rw [mul_pow, ← pow_mul]
        have e2 : (B * X ^ (n + 1)) ^ r = B ^ r * X ^ ((n + 1) * r) := by
          rw [mul_pow, ← pow_mul]
        rw [e1, e2, hK0, hL', pow_add]; ring
  have h6 : ‖Ψ x‖ * X ^ L ≤ C * (X ^ (n * n * N))⁻¹ := by
    have := hC x
    rw [← hX, pow_add] at this
    have hXp : 0 < X ^ (n * n * N) := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hXp]
    linarith
  have h7 : (X ^ (n * n * N))⁻¹ ≤ ∏ a, ∏ b, ((1 + ‖x a b‖) ^ N)⁻¹ := by
    simp only [Finset.prod_inv_distrib]
    apply inv_anti₀ (by positivity)
    calc ∏ a, ∏ b, (1 + ‖x a b‖) ^ N ≤ ∏ _a : Fin n, ∏ _b : Fin n, X ^ N :=
          Finset.prod_le_prod₀ (fun a _ => by positivity) (fun a _ =>
            Finset.prod_le_prod₀ (fun b _ => by positivity) (fun b _ =>
              pow_le_pow_left₀ (by positivity) (by linarith [ent_le x a b]) N))
      _ = X ^ (n * n * N) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        ring_nf
  have hΨ0 : 0 ≤ ‖Ψ x‖ := norm_nonneg _
  calc S ^ r * ‖Ψ x‖ * Real.exp (σ * Real.log D) = ‖Ψ x‖ * (S ^ r * Real.exp (σ * Real.log D)) := by ring
    _ ≤ ‖Ψ x‖ * (K0 * X ^ L) := mul_le_mul_of_nonneg_left h5 hΨ0
    _ = K0 * (‖Ψ x‖ * X ^ L) := by ring
    _ ≤ K0 * (C * (X ^ (n * n * N))⁻¹) := mul_le_mul_of_nonneg_left h6 hK00
    _ ≤ K0 * (C * ∏ a, ∏ b, ((1 + ‖x a b‖) ^ N)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 hC0) hK00
    _ = K0 * C * ∏ a, ∏ b, ((1 + ‖x a b‖) ^ N)⁻¹ := by ring

end GeneralLinearForms.GodementJacquet.ZetaIntegrability
