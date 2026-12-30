import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.PeriodFrames.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Frames
open Matrix MvPowerSeries ProP.Family
open ProP.Count (Mat)
open ProP.Comparison (HasTaylor hasTaylor hasTaylor_apply)
open ProP.Comparison.Model (map_pderiv algHom_C substAlgHom_subst fderiv_eq_sum_partialDeriv_mul)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω : Mat g ℂ} (M : Model ι Ω)

def sigma (z : Fin g → ℂ) : ℂ := M.form none (M.per⁻¹ *ᵥ Fin.append z 0)

def critical (z : Fin g → ℂ) : Fin (g + g) → ℂ := M.per⁻¹ *ᵥ Fin.append z fun a => MumfordTateTateForms.partialDerivAt a (sigma M) z / sigma M z

def criticalSeries (i : Fin (g + g)) : MvPowerSeries (Fin g) ℂ := ∑ j, C (M.per⁻¹ i j) *
  Fin.append X (fun a => pderiv a (frameGerm M.per (M.form none)) * (frameGerm M.per (M.form none))⁻¹) j

theorem hasTaylor_sigma : HasTaylor (sigma M) (frameGerm M.per (M.form none)) :=
  hasTaylor_frameGerm _ ((M.form_mem none).1 0)

theorem sigma_zero : sigma M 0 = 1 := by simp [sigma, append_zero_zero, form_origin]

theorem critical_zero : critical M 0 = 0 := by
  simp [critical, ← ((hasTaylor_sigma M).hasTaylor_pderiv _).constantCoeff_eq, form, M.frame.deriv, ← Pi.zero_def, append_zero_zero]

theorem hasTaylor_critical (i) : HasTaylor (fun z => critical M z i) (criticalSeries M i) := by
  simp only [critical, criticalSeries, mulVec, dotProduct]
  refine HasTaylor.sum (σ := Fin g) .univ fun j => HasTaylor.const_mul ?_ (M.per⁻¹ i j)
  induction j using Fin.addCases with
  | left a => simpa only [Fin.append_left] using hasTaylor_apply a
  | right a =>
    simpa only [Fin.append_right] using ((hasTaylor_sigma M).hasTaylor_pderiv a).div (hasTaylor_sigma M) (by simp [sigma_zero])

theorem integrals_eq (i) :
    M.integrals i = M.isNormalised.isTangent.expand (map (ι : ℂ →+* ℂ_[2]) (criticalSeries M i)) := by
  have inverse : map (ι : ℂ →+* ℂ_[2]) (frameGerm M.per (M.form none))⁻¹ = M.system.inv := by
    refine left_inv_eq_right_inv ?_ M.isNormalised.form_mul_inv
    rw [system_form, ← map_mul, MvPowerSeries.inv_mul_cancel _ (by simp [form, M.frame.value]), map_one]
  simp only [integrals, criticalSeries, map_sum, map_mul, map_C, algHom_C, smul_eq_C_mul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  induction j using Fin.addCases with
  | left a =>
    simp only [ProP.Comparison.ThetaLaw.quasiLog, Fin.append_left, map_X, ProP.Comparison.IsTangent.expand_X]
    rfl
  | right a =>
    rw [ProP.Comparison.ThetaLaw.quasiLog, Fin.append_right, Fin.append_right, map_mul, inverse, map_pderiv,
      ← system_form]
    rfl

theorem subst_integrals (P : MvPowerSeries (Fin (g + g)) ℂ) : subst M.integrals (map (ι : ℂ →+* ℂ_[2]) P) =
    M.isNormalised.isTangent.expand (map (ι : ℂ →+* ℂ_[2]) (subst (criticalSeries M) P)) := by
  have zero (i) : constantCoeff (criticalSeries M i) = 0 := by
    simp [(hasTaylor_critical M i).constantCoeff_eq, critical_zero]
  rw [map_subst (hasSubst_of_constantCoeff_zero zero), funext (integrals_eq M), ProP.Comparison.IsTangent.expand,
    substAlgHom_subst (hasSubst_of_constantCoeff_zero (by simp [zero]))]

theorem fderiv_critical {z} (hz : sigma M z ≠ 0) (v) : fderiv ℂ (M.form none) (critical M z) v =
    Real.pi * Complex.I * (v ⬝ᵥ riemannForm ℂ g *ᵥ critical M z) * M.form none (critical M z) := by
  have h := isFrame M
  obtain ⟨z', w', rfl⟩ := h.exists_eq v
  have e : fderiv ℂ (sigma M) z z' = (fun a => MumfordTateTateForms.partialDerivAt a (sigma M) z / sigma M z) ⬝ᵥ z' * sigma M z := by
    rw [fderiv_eq_sum_partialDeriv_mul, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by field_simp
  rw [critical]
  generalize (fun a => MumfordTateTateForms.partialDerivAt a (sigma M) z / sigma M z) = w at e
  unfold sigma at e
  rw [h.fderiv_eq (M.form_mem none), h.riemannForm_eq_legendre_relation, h.apply_eq (M.form_mem none) z w, e, dotProduct_comm z']
  push_cast
  ring

theorem integralsAreCritical (ι : ℂ ≃+* ℂ_[2]) : IntegralsAreCritical ι := fun g Ω M => by
  have comp {f P} (h : HasTaylor f P) := h.comp (hasTaylor_critical M) (critical_zero M)
  refine ⟨M.quotient_form, fun B f hf u hu u0 => ?_, fun j => ?_⟩
  · have e := ((comp (hasTaylor (hf.1 0))).mul (hasTaylor_frameGerm M.per (hu.1 0))).unique
      ((hasTaylor_frameGerm M.per (hf.1 0)).mul (comp (hasTaylor (hu.1 0)))) <| .of_forall fun z => by
        rw [critical, (isFrame M).apply_eq_cocycle_mul hf z fun _ => _ / _,
          (isFrame M).apply_eq_cocycle_mul hu z fun _ => _ / _]
        ring
    rw [quotient, mul_right_comm, MvPowerSeries.eq_mul_inv_iff_mul_eq (by simpa [constantCoeff_series])]
    simp only [subst_integrals, series, ← map_mul, e]
  · have T := hasTaylor ((M.form_mem none).1 0)
    have e := (comp (T.hasTaylor_pderiv j)).unique ((HasTaylor.sum .univ fun i =>
      (hasTaylor_critical M i).const_mul (Real.pi * Complex.I * riemannForm ℂ g j i)).mul (comp T)) <| by
        filter_upwards [(hasTaylor_sigma M).1.continuousAt.eventually_ne (y := 0) (by simp [sigma_zero])] with z hz
        rw [MumfordTateTateForms.partialDerivAt, fderiv_critical M hz, single_one_dotProduct]
        simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    simp only [← map_pderiv, subst_integrals, e]
    simp only [map_mul, map_sum, map_C, algHom_C, smul_eq_C_mul, integrals_eq, RingHom.coe_coe]

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Frames
