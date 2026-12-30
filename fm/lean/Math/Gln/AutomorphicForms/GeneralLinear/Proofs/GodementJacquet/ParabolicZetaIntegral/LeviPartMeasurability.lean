import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.LeviPart

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K]

theorem hf_unit {i l : ℕ} (hbl : BlockMatrixIdentities K i l) (Φ : GL (Fin (i + l)) K → ℂ) (s : ℂ) (a : Mx i K) (d : Mx l K)
    (ha : IsUnit (of a)) (hd : IsUnit (of d)) : LeviZetaIntegrand Φ s a d = Φ (bl ha.unit hd.unit) *
      exp ((s - ((i + l : ℕ) + 1) / 2) * Real.log ‖(of a).det‖) * exp ((s - ((i + l : ℕ) + 1) / 2) * Real.log ‖(of d).det‖) := by
  obtain ⟨hv, -⟩ := hbl.val ha.unit hd.unit
  have h0 : IsUnit (of (of.symm (bm a 0 d))) := by
    have : of (of.symm (bm a 0 d)) = (bl ha.unit hd.unit).val := by
      rw [hv]; simp only [IsUnit.unit_spec, Equiv.apply_symm_apply]; rfl
    rw [this]; exact Units.isUnit _
  have e0 : h0.unit = bl ha.unit hd.unit := Units.ext (by
    rw [IsUnit.unit_spec, hv]; simp only [IsUnit.unit_spec, Equiv.apply_symm_apply]; rfl)
  have hda : (of a).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 ha).ne_zero
  have hdd : (of d).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 hd).ne_zero
  unfold LeviZetaIntegrand ex0
  rw [dif_pos h0, e0, Equiv.apply_symm_apply, hbl.det, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 hda) (norm_ne_zero_iff.2 hdd), Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

theorem hf_zero {i l : ℕ} (hbl : BlockMatrixIdentities K i l) (Φ : GL (Fin (i + l)) K → ℂ) (s : ℂ) (a : Mx i K) (d : Mx l K)
    (h : ¬ (IsUnit (of a) ∧ IsUnit (of d))) : LeviZetaIntegrand Φ s a d = 0 := by
  unfold LeviZetaIntegrand ex0
  rw [dif_neg (fun h0 => h (unit_ad hbl a 0 d h0)), zero_mul]

theorem continuous_bm_zero (i l : ℕ) : Continuous (fun z : Mx i K × Mx l K => (of.symm (bm z.1 0 z.2) : Mx (i + l) K)) :=
  (continuous_bm₂ i l).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))

variable [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

theorem meas_Hf {i l : ℕ} (Φ : GL (Fin (i + l)) K → ℂ) (s : ℂ) (hex : Measurable (ex0 Φ)) :
    Measurable (fun z : Mx i K × Mx l K => LeviZetaIntegrand Φ s z.1 z.2) := by
  have gm := (continuous_bm_zero (K := K) i l).measurable
  unfold LeviZetaIntegrand
  exact (hex.comp gm).mul (Complex.measurable_exp.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp (Real.measurable_log.comp (meas_det.comp gm)))))

theorem exp_pow (t σ : ℝ) (i : ℕ) (ht : 0 < t) :
    t ^ i * Real.exp (σ * Real.log t) = Real.exp ((σ + i) * Real.log t) := by
  rw [add_mul, Real.exp_add, mul_comm, Real.exp_nat_mul, Real.exp_log ht]

end
end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
