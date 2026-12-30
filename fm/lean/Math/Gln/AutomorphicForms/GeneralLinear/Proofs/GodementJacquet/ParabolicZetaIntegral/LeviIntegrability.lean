import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.LeviPartMeasurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

theorem int_T (μ : Measure K) [SigmaFinite μ] {i l : ℕ} (hbl : BlockMatrixIdentities K i l) (r : ℕ) (B : ℝ) (Φ : GL (Fin (i + l)) K → ℂ) (hΦ : IsContinuousModerateGrowth r B Φ)
    (hex : Measurable (ex0 Φ)) (A : Mx i K → ℂ) (D : Mx l K → ℂ) (hA : Continuous A) (hD : Continuous D) (σ : ℝ)
    (hfA : Integrable (fun a => ex0 (fun y => (sz y : ℂ) ^ r) a * A a * Real.exp (σ * Real.log ‖(of a).det‖)) (muM μ i i))
    (hgD : Integrable (fun d => ex0 (fun y => (sz y : ℂ) ^ r) d * D d * Real.exp ((σ + i) * Real.log ‖(of d).det‖)) (muM μ l l))
    (s : ℂ) (hs : s.re - (((i + l : ℕ) : ℝ) + 1) / 2 = σ) :
    Integrable (fun z : Mx i K × Mx l K => ((‖(of z.2).det‖ ^ i : ℝ) : ℂ) * LeviZetaIntegrand Φ s z.1 z.2 * (A z.1 * D z.2))
      ((muM μ i i).prod (muM μ l l)) := by
  have hm : Measurable (fun z : Mx i K × Mx l K => ((‖(of z.2).det‖ ^ i : ℝ) : ℂ) * LeviZetaIntegrand Φ s z.1 z.2 * (A z.1 * D z.2)) :=
    ((Complex.measurable_ofReal.comp ((meas_det.comp measurable_snd).pow_const i)).mul (meas_Hf Φ s hex)).mul
      ((hA.measurable.comp measurable_fst).mul (hD.measurable.comp measurable_snd))
  have : SFinite (muM μ l l) := by unfold muM; infer_instance
  refine Integrable.mono' ((hfA.mul_prod hgD).norm.const_mul |B|) hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  obtain ⟨a, d⟩ := z
  dsimp only
  by_cases h : IsUnit (of a) ∧ IsUnit (of d)
  · rw [hf_unit hbl Φ s a d h.1 h.2]
    have hta : 0 < ‖(of a).det‖ := norm_pos_iff.2 ((isUnit_iff_isUnit_det _).1 h.1).ne_zero
    have htd : 0 < ‖(of d).det‖ := norm_pos_iff.2 ((isUnit_iff_isUnit_det _).1 h.2).ne_zero
    have hsA := one_le_sz' h.1.unit
    have hsD := one_le_sz' h.2.unit
    have hb := hΦ.2 _ _ (by nlinarith) (bn_sz_mul_sz_bl h.1.unit h.2.unit)
    have hb' : ‖Φ (bl h.1.unit h.2.unit)‖ ≤ |B| * (sz h.1.unit ^ r * sz h.2.unit ^ r) := by
      rw [← mul_pow]
      exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
    unfold ex0
    rw [dif_pos h.1, dif_pos h.2]
    simp only [norm_mul, Complex.norm_real, norm_pow, norm_ex, hs]
    rw [norm_norm, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ sz h.1.unit),
      Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ sz h.2.unit), Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← exp_pow _ σ i htd]
    have e1 := (Real.exp_pos (σ * Real.log ‖(of a).det‖)).le
    have e2 := (Real.exp_pos (σ * Real.log ‖(of d).det‖)).le
    have hAa := norm_nonneg (A a)
    have hDd := norm_nonneg (D d)
    have hti : 0 ≤ ‖(of d).det‖ ^ i := by positivity
    calc ‖(of d).det‖ ^ i * (‖Φ (bl h.1.unit h.2.unit)‖ * Real.exp (σ * Real.log ‖(of a).det‖) *
          Real.exp (σ * Real.log ‖(of d).det‖)) * (‖A a‖ * ‖D d‖)
        ≤ ‖(of d).det‖ ^ i * ((|B| * (sz h.1.unit ^ r * sz h.2.unit ^ r)) * Real.exp (σ * Real.log ‖(of a).det‖) *
          Real.exp (σ * Real.log ‖(of d).det‖)) * (‖A a‖ * ‖D d‖) := by gcongr
      _ = _ := by ring
  · rw [hf_zero hbl Φ s a d h, mul_zero, zero_mul, norm_zero]
    positivity

end
end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
