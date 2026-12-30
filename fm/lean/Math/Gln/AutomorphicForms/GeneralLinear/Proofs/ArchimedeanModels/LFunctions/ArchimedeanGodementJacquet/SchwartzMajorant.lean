import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.SplittingAtPlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GroupIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.Main

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetSchwartzIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability (hint measurable_extendByZero₂ md_det_le_factorial_pow_mul_P_pow P P_one continuous_detUnit₄ cmr m_pos)
variable {n : ℕ}

def GodementJacquetKernel (Ψ : Mx n ℝ → ℂ) (s : ℂ) (y : GL (Fin n) ℝ) : ℂ := Ψ y.val * (ch (0, s) (dt y) * (md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ))

lemma extendZero_mul_apply (F G : GL (Fin n) ℝ → ℂ) (x : Mx n ℝ) : ex0 (fun y => F y * G y) x = ex0 F x * ex0 G x := by
  unfold ex0; split_ifs <;> simp

lemma extendZero_add_apply (F G : GL (Fin n) ℝ → ℂ) (x : Mx n ℝ) : ex0 (fun y => F y + G y) x = ex0 F x + ex0 G x := by
  unfold ex0; split_ifs <;> simp

lemma extendZero_const_mul_apply_real (c : ℂ) (F : GL (Fin n) ℝ → ℂ) (x : Mx n ℝ) : ex0 (fun y => c * F y) x = c * ex0 F x := by
  unfold ex0; split_ifs <;> simp

lemma groupIntegrable_mul_of_bounded₂ {F G : GL (Fin n) ℝ → ℂ} (hF : IGc volume F) (hG : Continuous G) (C : ℝ) (hb : ∀ x, ‖G x‖ ≤ C) :
    IGc volume (fun x => F x * G x) := by
  unfold IGc at *
  have e : (fun x : Mx n ℝ => ex0 (fun y => F y * G y) x / md (of x).det ^ n) = fun x => ex0 G x * (ex0 F x / md (of x).det ^ n) := by
    funext x; rw [extendZero_mul_apply]; ring
  rw [e]
  refine hF.bdd_mul (c := |C|) (measurable_extendByZero₂ G hG).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  unfold ex0; split_ifs
  · exact (hb _).trans (le_abs_self _)
  · simp

lemma IGc_volume_add {F G : GL (Fin n) ℝ → ℂ} (hF : IGc volume F) (hG : IGc volume G) : IGc volume (fun x => F x + G x) := by
  unfold IGc at *
  have e : (fun x : Mx n ℝ => ex0 (fun y => F y + G y) x / md (of x).det ^ n) = fun x => ex0 F x / md (of x).det ^ n + ex0 G x / md (of x).det ^ n := by
    funext x; rw [extendZero_add_apply]; ring
  rw [e]; exact hF.add hG

lemma IGc_volume_const_mul (c : ℂ) {F : GL (Fin n) ℝ → ℂ} (hF : IGc volume F) : IGc volume (fun x => c * F x) := by
  unfold IGc at *
  have e : (fun x : Mx n ℝ => ex0 (fun y => c * F y) x / md (of x).det ^ n) = fun x => c * (ex0 F x / md (of x).det ^ n) := by
    funext x; rw [extendZero_const_mul_apply_real]; ring
  rw [e]; exact hF.const_mul c

lemma groupIntegral_add_real {F G : GL (Fin n) ℝ → ℂ} (hF : IGc volume F) (hG : IGc volume G) : GeneralLinearIntegral volume (fun x => F x + G x) = GeneralLinearIntegral volume F + GeneralLinearIntegral volume G := by
  unfold IGc at *
  unfold GeneralLinearIntegral
  rw [← integral_add hF hG]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [extendZero_add_apply]; ring

lemma groupIntegral_const_mul_real (c : ℂ) (F : GL (Fin n) ℝ → ℂ) : GeneralLinearIntegral volume (fun x => c * F x) = c * GeneralLinearIntegral volume F := by
  unfold GeneralLinearIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [extendZero_const_mul_apply_real]; ring

theorem integrableGL_of_le_schwartz_mul_det_pow (Ψ : 𝓢(Mx n ℝ, ℂ)) (F : GL (Fin n) ℝ → ℂ) (hF : Continuous F) (e : ℝ) (he : (n : ℝ) ≤ e)
    (hb : ∀ x, ‖F x‖ ≤ ‖Ψ x.val‖ * md (dt x).val ^ e) : IGc volume F := by
  unfold IGc
  set q : ℕ := ⌈e - n⌉₊ with hq
  set K : ℝ := (n.factorial : ℝ) ^ dd ℝ with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos)
  have hmeas : Measurable fun x : Mx n ℝ => ((md (of x).det : ℝ) : ℂ) ^ n := by
    have : Continuous fun x : Mx n ℝ => (of x).det := by fun_prop
    exact ((Complex.measurable_ofReal.comp ((by unfold md; fun_prop : Continuous (md : ℝ → ℝ)).comp this).measurable)).pow_const n
  refine Integrable.mono' ((hint volume Ψ (n * dd ℝ * q)).const_mul (K ^ q)) ((measurable_extendByZero₂ F hF).div hmeas).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have hP := P_one x
  by_cases h : IsUnit (of x)
  · have hD : 0 < md (of x).det := m_pos h.unit
    have h1 := hb h.unit
    have hv : (h.unit.val : Mx n ℝ) = x := rfl
    have hdt : (dt h.unit).val = (of x).det := rfl
    rw [hv, hdt] at h1
    have h2 : md (of x).det ^ (e - n) ≤ K ^ q * P x ^ (n * dd ℝ * q) := by
      have hB : 1 ≤ K * P x ^ (n * dd ℝ) := by
        have := one_le_pow₀ hP (n := n * dd ℝ); nlinarith
      calc md (of x).det ^ (e - n) ≤ (K * P x ^ (n * dd ℝ)) ^ (e - n) := Real.rpow_le_rpow hD.le (md_det_le_factorial_pow_mul_P_pow x) (by linarith)
        _ ≤ (K * P x ^ (n * dd ℝ)) ^ (q : ℝ) := Real.rpow_le_rpow_of_exponent_le hB (Nat.le_ceil _)
        _ = K ^ q * P x ^ (n * dd ℝ * q) := by rw [Real.rpow_natCast, mul_pow]; congr 1; exact (pow_mul _ _ _).symm
    have h3 : md (of x).det ^ e = md (of x).det ^ (e - n) * md (of x).det ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hD]; congr 1; ring
    simp only [ex0, dif_pos h]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hD.le, div_le_iff₀ (by positivity)]
    calc ‖F h.unit‖ ≤ ‖Ψ x‖ * (md (of x).det ^ (e - n) * md (of x).det ^ n) := by rw [← h3]; exact h1
      _ ≤ ‖Ψ x‖ * ((K ^ q * P x ^ (n * dd ℝ * q)) * md (of x).det ^ n) := by gcongr
      _ = _ := by ring
  · simp only [ex0, dif_neg h, zero_div, norm_zero]
    positivity

end GeneralLinearForms.Proofs₂.GodementJacquetSchwartzIntegrability
