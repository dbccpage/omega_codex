import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.IntegrationOnMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.HaarInversion

open MeasureTheory Set Matrix GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.GodementJacquet GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration
open scoped ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.GeneralLinearHaarMeasure₂

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

lemma modulus_multiplicative (x y : 𝕜) : md (x * y) = md x * md y := by simp [md, mul_pow]
lemma md_pos {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; positivity
lemma zero_le_modulus₃ (x : 𝕜) : 0 ≤ md x := by unfold md; positivity
lemma continuous_modulus_field : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop

def w (x : Mx n 𝕜) : ℝ := (md (of x).det)⁻¹ ^ n
def f (x : Mx n 𝕜) : ℝ≥0 := Real.toNNReal (w x)
def rho (μ : Measure 𝕜) : Measure (Mx n 𝕜) := (muM μ n n).withDensity fun x => (f x : ℝ≥0∞)
def nu (μ : Measure 𝕜) : Measure (GL (Fin n) 𝕜) := (rho μ).comap e

lemma w_nn (x : Mx n 𝕜) : 0 ≤ w x := by unfold w; have := zero_le_modulus₃ (of x).det; positivity
lemma wm : Measurable (w : Mx n 𝕜 → ℝ) := ((continuous_modulus_field.comp cont_det).measurable.inv).pow_const n
lemma fm : Measurable (f : Mx n 𝕜 → ℝ≥0) := wm.real_toNNReal
lemma w_mul (x y : Mx n 𝕜) : w (of.symm (of x * of y)) = w x * w y := by
  have h2 : (of (of.symm (of x * of y))).det = (of x).det * (of y).det := Matrix.det_mul _ _
  rw [w, w, w, h2, modulus_multiplicative, mul_inv, mul_pow]
lemma w_pos (g : GL (Fin n) 𝕜) : 0 < w (e g) := by
  have h2 : (of (e g)).det = g.val.det := rfl
  have := md_pos (det_ne g)
  rw [w, h2]; positivity

theorem rho_map (μ : Measure 𝕜) (T : Mx n 𝕜 → Mx n 𝕜) (hT : Measurable T) (c : ℝ) (hc : 0 < c)
    (hw : ∀ x, w (T x) = c * w x) (hs : (muM μ n n).map T = ENNReal.ofReal c • muM μ n n) :
    (rho μ).map T = rho μ := by
  ext S hS
  have hf : Measurable fun x : Mx n 𝕜 => (f x : ℝ≥0∞) := fm.coe_nnreal_ennreal
  rw [Measure.map_apply hT hS, rho, withDensity_apply _ (hT hS), withDensity_apply _ hS]
  have h1 := setLIntegral_map (μ := muM μ n n) hS hf hT
  rw [hs, Measure.restrict_smul, lintegral_smul_measure] at h1
  have h2 : ∀ x : Mx n 𝕜, (f (T x) : ℝ≥0∞) = ENNReal.ofReal c * f x := by
    intro x
    simp only [f, hw]
    rw [Real.toNNReal_mul hc.le, ENNReal.coe_mul]; rfl
  simp only [h2] at h1
  rw [lintegral_const_mul _ hf, smul_eq_mul] at h1
  exact ((ENNReal.mul_right_inj (by simpa using hc) ENNReal.ofReal_ne_top).1 h1).symm

theorem map_nu (μ : Measure 𝕜) (hU : ∀ᵐ x ∂muM μ n n, IsUnit (of x)) : (nu μ).map e = rho (n := n) μ := by
  rw [nu, me.map_comap, range_e]
  apply Measure.restrict_eq_self_of_ae_mem
  exact (withDensity_absolutelyContinuous _ _).ae_le hU

theorem nu_map (μ : Measure 𝕜) (hU : ∀ᵐ x ∂muM μ n n, IsUnit (of x)) (τ : GL (Fin n) 𝕜 → GL (Fin n) 𝕜)
    (hτ : Measurable τ) (T : Mx n 𝕜 → Mx n 𝕜) (hT : Measurable T) (hc : ∀ g, e (τ g) = T (e g))
    (h : (rho μ).map T = rho μ) : (nu μ).map τ = nu μ := by
  have h1 : ((nu μ).map τ).map e = (nu μ).map e := by
    rw [Measure.map_map me.measurable hτ]
    have : e ∘ τ = T ∘ (e : GL (Fin n) 𝕜 → Mx n 𝕜) := funext hc
    rw [this, ← Measure.map_map hT me.measurable, map_nu μ hU, h]
  rw [← me.comap_map ((nu μ).map τ), h1, me.comap_map]

theorem ex_val (F : GL (Fin n) 𝕜 → ℂ) : ex0 F ∘ e = F := by
  funext u
  have h : IsUnit (of (e u)) := u.isUnit
  simp only [Function.comp, ex0, dif_pos h]
  congr 1
  exact Units.ext rfl

theorem smul_ex (F : GL (Fin n) 𝕜 → ℂ) :
    (fun x : Mx n 𝕜 => f x • ex0 F x) = fun x => ex0 F x / md (of x).det ^ n := by
  funext x
  rw [NNReal.smul_def, f, Real.coe_toNNReal _ (w_nn x), Complex.real_smul, div_eq_inv_mul, w]
  push_cast; rw [inv_pow]

theorem int_iff (μ : Measure 𝕜) (hU : ∀ᵐ x ∂muM μ n n, IsUnit (of x)) (F : GL (Fin n) 𝕜 → ℂ) :
    IGc μ F ↔ Integrable F (nu μ) := by
  rw [← ex_val F, ← me.integrable_map_iff, map_nu μ hU, rho,
    integrable_withDensity_iff_integrable_smul fm, smul_ex, ex_val]
  rfl

theorem int_eq (μ : Measure 𝕜) (hU : ∀ᵐ x ∂muM μ n n, IsUnit (of x)) (F : GL (Fin n) 𝕜 → ℂ) :
    GeneralLinearIntegral μ F = ∫ t, F t ∂(nu μ) := by
  have h : ∫ t, F t ∂(nu μ) = ∫ t, ex0 F (e t) ∂(nu μ) := by
    congr 1; exact (ex_val F).symm
  rw [h, ← me.integral_map, map_nu μ hU, rho, integral_withDensity_eq_integral_smul fm, smul_ex]
  rfl

end GeneralLinearForms.Proofs₂.GeneralLinearHaarMeasure₂
