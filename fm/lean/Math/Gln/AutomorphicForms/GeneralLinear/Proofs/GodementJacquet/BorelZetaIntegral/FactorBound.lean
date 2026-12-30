import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BorelZetaIntegral.Integrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

theorem chi_meas {χ : Kˣ → ℂ} (hc : Continuous χ) : Measurable fun t : K => if h : t = 0 then 0 else χ (Units.mk0 t h) := by
  apply measurable_of_continuousOn_compl_singleton 0
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict {(0 : K)}ᶜ (fun t : K => if h : t = 0 then 0 else χ (Units.mk0 t h)) =
      χ ∘ fun t : ({(0 : K)}ᶜ : Set K) => Units.mk0 t.1 t.2 := by
    ext t; simp [Set.domRestrict, dif_neg (show t.1 ≠ 0 from t.2)]
  rw [this]
  refine hc.comp (Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩)
  show Continuous fun t : ({(0 : K)}ᶜ : Set K) => (t.1)⁻¹
  exact continuous_subtype_val.inv₀ fun t => t.2

theorem tri_cont : Continuous (fun b : Tri n → K => (tri b : Mx n K)) := by
  refine continuous_pi fun a => continuous_pi fun c => ?_
  unfold tri
  by_cases h : a ≤ c
  · simp only [of_apply, dif_pos h]; exact continuous_apply _
  · simp only [of_apply, dif_neg h]; exact continuous_const

theorem measurable_borelZetaIntegrand {χ : ℕ → Kˣ → ℂ} (hχ : IsModerateCharacterFamily χ) (Ψ : Mx n K → ℂ) (hΨ : Continuous Ψ) (s : ℂ) : Measurable (borelZetaIntegrand χ Ψ s) := by
  unfold borelZetaIntegrand
  refine (hΨ.comp tri_cont).measurable.mul (Finset.measurable_prod _ fun i _ => ?_)
  refine ((chi_meas (hχ.2 i).1).comp (measurable_pi_apply _)).mul ?_
  exact Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
    (Real.measurable_log.comp (measurable_norm.comp (measurable_pi_apply _)))))

theorem fac_bd (χ : Kˣ → ℂ) (c : ℕ) (hc : ∀ t, ‖χ t‖ ≤ max ‖t.val‖ ‖t.val‖⁻¹ ^ c) (s : ℂ) (hs : 1 + c ≤ s.re) (A : ℕ)
    (hA : s.re - 1 + c ≤ A) (t : K) :
    ‖(if h : t = 0 then 0 else χ (Units.mk0 t h)) * exp ((s - 1) * Real.log ‖t‖)‖ ≤ (1 + ‖t‖) ^ A := by
  by_cases h0 : t = 0
  · rw [dif_pos h0, zero_mul, norm_zero]; positivity
  rw [dif_neg h0, norm_mul, Complex.norm_exp]
  have hp : 0 < ‖t‖ := norm_pos_iff.2 h0
  have hre : ((s - 1) * (Real.log ‖t‖ : ℂ)).re = (s.re - 1) * Real.log ‖t‖ := by simp
  rw [hre, mul_comm (s.re - 1), ← Real.rpow_def_of_pos hp]
  have h1 := hc (Units.mk0 t h0)
  simp only [Units.val_mk0] at h1
  have hA' : (1 + ‖t‖) ^ (A : ℝ) = (1 + ‖t‖) ^ A := Real.rpow_natCast _ _
  rcases le_total 1 ‖t‖ with h | h
  · rw [max_eq_left ((inv_le_one₀ hp).2 h |>.trans h)] at h1
    calc _ ≤ ‖t‖ ^ c * ‖t‖ ^ (s.re - 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ‖t‖ ^ ((c : ℝ) + (s.re - 1)) := by rw [Real.rpow_add hp, Real.rpow_natCast]
      _ ≤ ‖t‖ ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
      _ ≤ (1 + ‖t‖) ^ (A : ℝ) := Real.rpow_le_rpow hp.le (by linarith) (by positivity)
      _ = _ := hA'
  · rw [max_eq_right (h.trans ((one_le_inv₀ hp).2 h))] at h1
    calc _ ≤ ‖t‖⁻¹ ^ c * ‖t‖ ^ (s.re - 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ‖t‖ ^ ((s.re - 1) - c) := by
          rw [Real.rpow_sub hp (s.re - 1) c, Real.rpow_natCast, inv_pow, div_eq_mul_inv, mul_comm]
      _ ≤ 1 := Real.rpow_le_one hp.le h (by linarith)
      _ ≤ _ := one_le_pow₀ (by linarith [norm_nonneg t])
end

end GeneralLinearForms.GodementJacquet.BorelZetaIntegralFormula
