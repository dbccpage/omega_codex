import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.GammaReflection
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentCoordinates

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankTwoWhittakerFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

abbrev T2 : Type := {p : Fin 2 × Fin 2 // p.1 < p.2}

theorem dd1 : dd ℝ = 1 := by unfold dd; exact Module.finrank_self ℝ

theorem sd_vol (μ : Measure ℝ) (h : IsSelfDualMeasure μ) : μ = volume := by
  obtain ⟨hμ, hG⟩ := h
  have e := Measure.isAddLeftInvariant_eq_smul μ (volume : Measure ℝ)
  have g : ∫ x : ℝ, Real.exp (-Real.pi * dd ℝ * ‖x‖ ^ 2) = 1 := by
    have := integral_gaussian Real.pi
    rw [div_self Real.pi_ne_zero, Real.sqrt_one] at this
    rw [← this]; congr 1; funext x; rw [dd1]; simp
  rw [e, integral_smul_nnreal_measure, g] at hG
  have hc : Measure.addHaarScalarFactor μ (volume : Measure ℝ) = 1 := by
    apply NNReal.coe_injective
    simpa [NNReal.smul_def] using hG
  rw [e, hc, one_smul]

instance : Unique T2 := ⟨⟨⟨(0, 1), by simp⟩⟩, fun ⟨⟨a, b⟩, h⟩ => by
  have h' : a.val < b.val := h
  have ha : a = 0 := Fin.ext (by simp; omega)
  have hb : b = 1 := Fin.ext (by simp; omega)
  subst ha hb; rfl⟩

theorem mp_T2 (μ : Measure ℝ) [SigmaFinite μ] : MeasurePreserving (MeasurableEquiv.funUnique T2 ℝ) (Measure.pi fun _ => μ) μ := by
  convert measurePreserving_funUnique μ T2

theorem cst (x : T2 → ℝ) : (fun _ => MeasurableEquiv.funUnique T2 ℝ x) = x := by
  funext p; show x default = x p; rw [Subsingleton.elim p default]

theorem int_T2 (μ : Measure ℝ) [SigmaFinite μ] (H : (T2 → ℝ) → ℂ) : ∫ x, H x ∂(Measure.pi fun _ => μ) = ∫ y, H (fun _ => y) ∂μ := by
  rw [← (mp_T2 μ).integral_comp (MeasurableEquiv.funUnique T2 ℝ).measurableEmbedding]
  congr 1; funext x; rw [cst]

theorem integrable_pi_T2_of_integrable_const (μ : Measure ℝ) [SigmaFinite μ] (H : (T2 → ℝ) → ℂ) (h : Integrable (fun y => H (fun _ => y)) μ) : Integrable H (Measure.pi fun _ => μ) := by
  have := ((mp_T2 μ).integrable_comp_emb (MeasurableEquiv.funUnique T2 ℝ).measurableEmbedding).2 h
  have e : (fun y => H (fun _ => y)) ∘ (MeasurableEquiv.funUnique T2 ℝ) = H := by funext x; show H _ = _; rw [cst]
  rwa [e] at this

def E : Matrix (Fin 2) (Fin 2) ℝ := single 0 1 1
def nn (y : ℝ) : GL (Fin 2) ℝ := nN fun _ => y

theorem nn_val (y : ℝ) : (nn y).val = 1 + y • E := by
  ext a b
  rw [nn, GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_val]; unfold GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.UpperUnitriangularMatrix₂ E
  fin_cases a <;> fin_cases b <;> simp

theorem elementary_nilpotent_mul_self : E * E = 0 := by unfold E; simp

theorem sup_nn (y : ℝ) : sup 0 (nn y) = y := by
  unfold sup; rw [nn_val]; simp [Fin.sum_univ_two, E, Matrix.single_apply]

theorem ek_neg_real_eq_exp (y : ℝ) : ek (-(1 * y) : ℝ) = exp (-(2 * Real.pi * I * y)) := by
  unfold ek; rw [dd1]; congr 1; simp

theorem conj_id (y : ℝ) (τ : ℝˣ) (o : GL (Fin 2) ℝ) :
    wl 2 * nn y * (dg ![τ, 1] * o) = 1 * dg ![1, τ] * (wl 2 * nn (τ.val⁻¹ * y) * o) := by
  have h : wl 2 * nn y * dg ![τ, 1] = dg ![1, τ] * (wl 2 * nn (τ.val⁻¹ * y)) := by
    apply Units.ext
    simp only [Units.val_mul, nn_val]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [wl, dg, E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [← mul_assoc, h, one_mul]; simp only [mul_assoc]

theorem curve (s : ℝ) : HasDerivAt (fun u => (wl 2 * nn u : GL (Fin 2) ℝ).val) ((wl 2 : GL (Fin 2) ℝ).val * E) s := by
  have e : (fun u => (wl 2 * nn u : GL (Fin 2) ℝ).val) = fun u : ℝ => (wl 2 : GL (Fin 2) ℝ).val + u • ((wl 2 : GL (Fin 2) ℝ).val * E) := by
    funext u; rw [Units.val_mul, nn_val, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  rw [e]
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
  show HasDerivAt (fun u : ℝ => (wl 2 : GL (Fin 2) ℝ).val a b + u * ((wl 2 : GL (Fin 2) ℝ).val * E) a b) _ s
  simpa using ((hasDerivAt_id s).mul_const (((wl 2 : GL (Fin 2) ℝ).val * E) a b)).const_add ((wl 2 : GL (Fin 2) ℝ).val a b)

theorem ad_E (s : ℝ) : (wl 2 * nn s : GL (Fin 2) ℝ)⁻¹.val * ((wl 2 : GL (Fin 2) ℝ).val * E) = E := by
  have h : (wl 2 : GL (Fin 2) ℝ).val * E = (wl 2 * nn s : GL (Fin 2) ℝ).val * E := by
    rw [Units.val_mul, nn_val, Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, elementary_nilpotent_mul_self, smul_zero, add_zero]
  rw [h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

end GeneralLinearForms.Proofs₂.RankTwoWhittakerFormula
