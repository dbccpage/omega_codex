import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionDerivatives.DerivativeOfIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.EigenvectorExistence
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.WhittakerModel

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries (V U uv vl ex ex_deriv ex_zero U_open mem_U mulL mulL_apply)
open GeneralLinearForms.Proofs₂.GammaFactorGrowth (extendZero_apply_val continuousOn_extendZero_isUnit)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem unit_iff (m : V 𝕜 n) : IsUnit (Matrix.of m) ↔ m ∈ U 𝕜 n := (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero

theorem unit_set : {x : Mx n 𝕜 | IsUnit (Matrix.of x)} = U 𝕜 n := Set.ext unit_iff

def LF (X : Matrix (Fin n) (Fin n) 𝕜) (F : GL (Fin n) 𝕜 → ℂ) (y : GL (Fin n) 𝕜) : ℂ := fderiv ℝ (ex0 F) (vl y) (uv (X * y.val))

def CKp (N : ℕ) (F : GL (Fin n) 𝕜 → ℂ) : Prop := Cpt (ex0 F) ∧ ContDiff ℝ N (ex0 F)

theorem fderiv_ex0_eq_zero_of_not_isUnit {F : GL (Fin n) 𝕜 → ℂ} (hF : Cpt (ex0 F)) (m : V 𝕜 n) (hm : ¬ IsUnit (Matrix.of m)) : fderiv ℝ (ex0 F) m = 0 := by
  by_contra h
  exact hm (hF.2.2 (support_fderiv_subset ℝ h))

theorem extendZero_leftField_eq_fderiv (X : Matrix (Fin n) (Fin n) 𝕜) {F : GL (Fin n) 𝕜 → ℂ} (hF : Cpt (ex0 F)) :
    ex0 (LF X F) = fun m : V 𝕜 n => fderiv ℝ (ex0 F) m (uv (X * Matrix.of m)) := by
  funext m
  by_cases hm : IsUnit (Matrix.of m)
  · have : m = vl hm.unit := rfl
    rw [this]
    exact extendZero_apply_val _ _
  · rw [fderiv_ex0_eq_zero_of_not_isUnit hF m hm]
    unfold ex0
    rw [dif_neg hm]; rfl

theorem CKp_LF_of_succ (X : Matrix (Fin n) (Fin n) 𝕜) {F : GL (Fin n) 𝕜 → ℂ} {N : ℕ} (hF : CKp (N + 1) F) : CKp N (LF X F) := by
  have hl : (fun y : V 𝕜 n => uv (X * Matrix.of y)) = mulL X 1 := by
    funext y; rw [mulL_apply, Matrix.mul_one]
  have hcd : ContDiff ℝ N (ex0 (LF X F)) := by
    rw [extendZero_leftField_eq_fderiv X hF.1]
    have h1 : ContDiff ℝ N (fderiv ℝ (ex0 F)) := hF.2.fderiv_right (by norm_cast)
    have h2 : ContDiff ℝ N fun y : V 𝕜 n => uv (X * Matrix.of y) := by rw [hl]; exact (mulL X 1).contDiff
    exact h1.clm_apply h2
  have hsup : Function.support (ex0 (LF X F)) ⊆ Function.support (fderiv ℝ (ex0 F)) := by
    intro m hm h
    apply hm
    rw [extendZero_leftField_eq_fderiv X hF.1]
    simp only [h]; rfl
  refine ⟨⟨hcd.continuous, (hF.1.2.1.fderiv ℝ).mono hsup, ?_⟩, hcd⟩
  exact (closure_mono hsup).trans ((tsupport_fderiv_subset ℝ).trans hF.1.2.2)

theorem CKp_of_succ {F : GL (Fin n) 𝕜 → ℂ} {N : ℕ} (hF : CKp (N + 1) F) : CKp N F := ⟨hF.1, hF.2.of_le (by norm_cast; omega)⟩

def psi (Φ : GL (Fin n) 𝕜 → ℂ) (m : V 𝕜 n) : ℂ := ex0 Φ m / md (Matrix.of m).det ^ n

theorem psi_cont {Φ : GL (Fin n) 𝕜 → ℂ} (hΦ : Continuous Φ) : ContinuousOn (psi Φ) (U 𝕜 n) := by
  have h1 : ContinuousOn (ex0 Φ) (U 𝕜 n) := by rw [← unit_set]; exact continuousOn_extendZero_isUnit Φ hΦ
  have h2 : Continuous fun m : V 𝕜 n => ((md (Matrix.of m).det : ℂ)) ^ n := by
    unfold md
    have : Continuous fun m : V 𝕜 n => (Matrix.of m).det := Continuous.matrix_det continuous_id
    fun_prop
  refine h1.div h2.continuousOn fun m hm => ?_
  have : 0 < md (Matrix.of m).det := by unfold md; exact pow_pos (norm_pos_iff.2 hm) _
  exact pow_ne_zero _ (ofReal_ne_zero.2 this.ne')

theorem psi_zero (Φ : GL (Fin n) 𝕜 → ℂ) (m : V 𝕜 n) (hm : m ∉ U 𝕜 n) : psi Φ m = 0 := by
  unfold psi ex0
  rw [dif_neg fun h => hm ((unit_iff m).1 h)]; simp

theorem pt_eq (G Φ : GL (Fin n) 𝕜 → ℂ) (θ : V 𝕜 n → ℂ) (h : ∀ y, θ (vl y) = G y) (m : V 𝕜 n) :
    ex0 (fun x => G x * Φ x) m / md (Matrix.of m).det ^ n = θ m * psi Φ m := by
  unfold psi
  by_cases hm : IsUnit (Matrix.of m)
  · have e : m = vl hm.unit := rfl
    have e1 : ex0 (fun x => G x * Φ x) m = G hm.unit * Φ hm.unit := by unfold ex0; rw [dif_pos hm]
    have e2 : ex0 Φ m = Φ hm.unit := by unfold ex0; rw [dif_pos hm]
    rw [e1, e2, ← h, ← e]; ring
  · unfold ex0
    rw [dif_neg hm, dif_neg hm]; simp

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

theorem loc_der (X : Matrix (Fin n) (Fin n) 𝕜) {F Φ : GL (Fin n) 𝕜 → ℂ} (hF : CKp 1 F) (hΦ : Continuous Φ) :
    HasDerivAt (fun t : ℝ => GeneralLinearIntegral μ fun x => F (ex X t * x) * Φ x) (GeneralLinearIntegral μ fun x => LF X F x * Φ x) 0 := by
  have : (muM μ n n).IsAddHaarMeasure := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar μ
  have h := der (muM μ n n) X (φ := ex0 F) (ψ := psi Φ) (by exact_mod_cast hF.2) hF.1.2.1 (by rw [← unit_set]; exact hF.1.2.2) (psi_cont hΦ) (psi_zero Φ)
  have e1 : (fun t : ℝ => GeneralLinearIntegral μ fun x => F (ex X t * x) * Φ x) = fun t : ℝ => ∫ m, ex0 F (ac X t m) * psi Φ m ∂muM μ n n := by
    funext t
    unfold GeneralLinearIntegral
    congr 1
    funext m
    exact pt_eq _ Φ (fun m => ex0 F (ac X t m)) (fun y => extendZero_apply_val F (ex X t * y)) m
  have e2 : (GeneralLinearIntegral μ fun x => LF X F x * Φ x) = ∫ m, fderiv ℝ (ex0 F) m (uv (X * Matrix.of m)) * psi Φ m ∂muM μ n n := by
    unfold GeneralLinearIntegral
    congr 1
    funext m
    exact pt_eq _ Φ (fun m => fderiv ℝ (ex0 F) m (uv (X * Matrix.of m))) (fun y => rfl) m
  rw [e1, e2]
  exact h

theorem km {F : GL (Fin n) 𝕜 → ℂ} (hF : Cpt (ex0 F)) : IsRapidlyIntegrableKernel μ F := by
  have h := RealCapelliEigenvalues.admissibleKernel_of_compactSupport_matrix μ hF
  simpa only [extendZero_apply_val] using h

def cN (F : GL (Fin n) 𝕜 → ℂ) : ℝ := ∫ m : Mx n 𝕜, ‖ex0 F m / md (Matrix.of m).det ^ n‖ ∂muM μ n n

theorem norm_groupIntegral_mul_le₂ {F Φ : GL (Fin n) 𝕜 → ℂ} (hF : Cpt (ex0 F)) {B : ℝ} (hB : ∀ x, ‖Φ x‖ ≤ B) : ‖GeneralLinearIntegral μ fun x => F x * Φ x‖ ≤ cN μ F * B := by
  have hi : IGc μ F := by
    have := (km μ hF).2 0
    simpa using this
  unfold GeneralLinearIntegral cN
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const B) (ae_of_all _ fun m => ?_)
  unfold ex0
  split_ifs with hm
  · rw [norm_div, norm_div, norm_mul]
    have := hB hm.unit
    have h0 : 0 ≤ ‖F hm.unit‖ := norm_nonneg _
    rw [div_mul_eq_mul_div]
    gcongr
  · simp

end GeneralLinearForms.Proofs₂.ConvolutionDerivatives
