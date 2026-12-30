import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.BasicExponents

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularIntegralBasicBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.St_hg → ArchimedeanRankinSelberg.St_inf → ArchimedeanRankinSelberg.LowerIwasawaMeasureFormula → ArchimedeanRankinSelberg.UnipotentAbsIntegralTransform → ArchimedeanRankinSelberg.JacquetIntegralConvergenceBound → ArchimedeanRankinSelberg.PrincipalSeriesTriangularBound := by
  intro _ _ hinf hlwk hgkn hgk 𝕜 _ _ _ μ hμ r ν hν X hX hp
  have := hμ
  have := hν.1
  obtain ⟨c₁, hc₁, hmap⟩ := hlwk 𝕜 μ hμ r ν hν
  obtain ⟨c₂, hc₂, hI, -⟩ := hinf 𝕜 μ hμ r ν hν
  obtain ⟨C, hC⟩ := hgk 𝕜 μ hμ r X hX hp
  refine ⟨c₁ / c₂ * C, fun F hF B hB A hA hAi => ?_⟩
  have hFc : Continuous F := ModulusPowerProductNorm.f_cont F hF.1
  have hsc := LeftTriangularIntegral.sc (𝕜 := 𝕜) (n := r)
  set Φ : GL (Fin r) 𝕜 → ℝ≥0∞ := fun h => ‖F (wl r * h)‖ₑ * A h with hΦd
  have hΦ : Measurable Φ := ((hFc.comp (continuous_const.mul continuous_id)).measurable.enorm).mul hA
  have e1 := lintegral_triangular_eq_mul_lintegral μ ν c₁ hmap Φ hΦ
  have e2 := hI Φ hΦ
  refine (le_of_eq e1).trans ?_
  have e3 : ∫⁻ x, Φ x ∂mG μ r = (ENNReal.ofReal c₂)⁻¹ * (ENNReal.ofReal c₂ * ∫⁻ x, Φ x ∂mG μ r) := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc₂).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [e3, e2, mul_assoc, ENNReal.ofReal_mul (div_pos hc₁ hc₂).le, ENNReal.ofReal_div_of_pos hc₂, div_eq_mul_inv, mul_assoc, mul_assoc]
  refine mul_le_mul_right (mul_le_mul_right ?_ _) _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hν.2.1] with o ho
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [LeftTriangularIntegral.ae_ne (r := r) μ] with t ht
  have p1 : ∀ u : {p : Fin r × Fin r // p.1 < p.2} → 𝕜, Φ (nN u * gm (of.symm (diagonal t)) * o) * ENNReal.ofReal (∏ i : Fin r, md (t i) ^ (2 * (i.val : ℝ) - r)) =
      ‖F (wl r * nN u * (1 * dg (fun i => Units.mk0 _ (ht i)) * o))‖ₑ * (A (gm (of.symm (diagonal t)) * o) * ENNReal.ofReal (∏ i : Fin r, md (t i) ^ (2 * (i.val : ℝ) - r))) := by
    intro u
    rw [hΦd]
    simp only
    rw [mul_assoc (nN u), hAi _ _ (UnipotentGroupHaarMeasure.nN_uni u), gl_diagonal_eq_diagonalUnit ht, one_mul, mul_assoc, mul_assoc (wl r)]
  simp only [p1]
  have hm : Measurable fun u : {p : Fin r × Fin r // p.1 < p.2} → 𝕜 => ‖F (wl r * nN u * (1 * dg (fun i => Units.mk0 _ (ht i)) * o))‖ₑ :=
    (hFc.comp ((continuous_const.mul UnipotentGroupHaarMeasure.nN_cont).mul continuous_const)).measurable.enorm
  rw [lintegral_mul_const _ hm,
    hgkn 𝕜 μ hμ r X F hF 1 _ o (LeftTriangularIntegral.uni_one)]
  have p2 := expo (fun i => md (t i)) (fun i => zero_lt_modulus_of_ne_zero (ht i)) (fun i => (X.getD (r - 1 - i.val) 0).2.re)
  simp only [Units.val_mk0]
  rw [← p2]
  calc _ = (∫⁻ z, ‖F (wl r * nN z * o)‖ₑ ∂(Measure.pi fun _ => μ)) * (A (gm (of.symm (diagonal t)) * o) *
        (ENNReal.ofReal (∏ i : Fin r, md (t i) ^ ((X.getD (r - 1 - i.val) 0).2.re + ((r : ℝ) - 1) / 2 - i.val)) * ENNReal.ofReal (∏ i : Fin r, md (t i) ^ (2 * (i.val : ℝ) - r)))) := by ring
    _ ≤ _ := mul_le_mul_left (Kb μ X C hC F hF B hB o ho) _

end GeneralLinearForms.Proofs₂.TriangularIntegralBasicBound
