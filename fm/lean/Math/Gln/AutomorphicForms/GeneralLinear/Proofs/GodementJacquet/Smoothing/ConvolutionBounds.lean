import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Smoothing.ConvolutionEigenfunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionIntegralBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V uv)
open GeneralLinearForms.GodementJacquet.SmoothingBound (kc k0 kw good_k0 good_iteratedKernelDerivative continuous_dl₃ dl)
open GeneralLinearForms.GodementJacquet.ConvolutionSmoothness (kc_apply_one e_uniq smooth_convolution_compact_support cont_joint)

variable {n : ℕ}

theorem norm_ex0_mul_dl_le (f : GL (Fin n) ℝ → ℂ) (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B) (κ : V n → ℂ) (x : V n) :
    ‖ex0 (fun y => f y * dl y) x * κ x‖ ≤ B * ‖ex0 (fun y => dl y) x * κ x‖ := by
  unfold ex0
  by_cases h : IsUnit (of x)
  · simp only [dif_pos h, norm_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hB _) (by positivity)
  · simp only [dif_neg h, zero_mul, norm_zero, mul_zero, le_refl]

theorem integrable_ex0_dl_mul {κ : V n → ℂ} (hκ : Cpt κ) : Integrable (fun x => ex0 (fun y => dl y) x * κ x) (muM (volume : Measure ℝ) n n) := by
  have hc : Continuous fun x : V n => ex0 (fun y => dl y) x * κ x :=
    (cont_joint (fun (_ : Unit) y => dl y) (continuous_dl₃.comp continuous_snd) hκ).comp ((continuous_const (y := ())).prodMk continuous_id)
  exact hc.integrable_of_hasCompactSupport hκ.2.1.mul_left

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_r1 → St_lcR → St_lin → DifferentiationUnderIntegralGL → RealPlaceAdelicEmbedding → RealConvolutionSobolevSmoothing := by
  intro _ h1 hlc hlin hdui hgl k _ _ _ _ n τ e Φ Φ' β hΦz hβ hβs hcv
  obtain ⟨hΦ, ⟨B, hB⟩, hQ, hZ⟩ := hΦz
  have hl := fun g => ((hlin ℝ volume OO PolynomialGaussianFunctions hlc.2).2 n n).2.2.1 g
  have hj : Continuous (infinitePlaceEmbedding (InfinitePlace.mk τ) e : GL (Fin n) ℝ →* G k n) := by
    obtain ⟨e0, ι, hι, hG⟩ := hgl k τ
    rw [e_uniq e e0, ← (hι n).1]
    exact (hG.hm n).1
  set j : GL (Fin n) ℝ →* G k n := infinitePlaceEmbedding (InfinitePlace.mk τ) e with hjd
  have hf : ∀ g, Continuous fun y => Φ (g * j y) := fun g => hΦ.comp (continuous_const.mul hj)
  have hcv' : ∀ g, (fun h => Φ' (g * j h)) =
      fun h => ∫ x, ex0 (fun y => (fun y => Φ (g * j y)) (h * y)) x * β x ∂muM volume n n := by
    intro g; funext h
    rw [hcv (g * j h)]
    simp only [map_mul, mul_assoc]
  have hsm : SmoothAt j Φ' := by
    intro g
    obtain ⟨P, hP, hP'⟩ := (smooth_convolution_compact_support hdui hl hβ hβs (hf g)).1 1
    refine ⟨P, hP, fun h => ?_⟩
    rw [← hP' h, congrFun (hcv' g) h]
    simp only [one_mul, MonoidHom.id_apply]
  refine ⟨hsm, fun w => ?_⟩
  have hκ := (good_iteratedKernelDerivative (good_k0 hβ hβs) w).cpt
  have e1 : wj j w Φ' =
      fun g => ∫ x, ex0 (fun y => Φ (g * j y) * dl y) x * kw w (k0 β) x ∂muM volume n n := by
    funext g
    show wd w (fun x => Φ' (g * j x)) 1 = _
    rw [hcv' g, (smooth_convolution_compact_support hdui hl hβ hβs (hf g)).2 w 1]
    simp only [kc_apply_one]
    rfl
  rw [e1]
  refine ⟨?_, ⟨B * ∫ x, ‖ex0 (fun y => dl y) x * kw w (k0 β) x‖ ∂muM volume n n, fun g => ?_⟩, fun γ g hγ => ?_, fun x g => ?_⟩
  · rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support hκ.2.1 ?_ fun g x _ hx => ?_
    · refine Continuous.continuousOn ?_
      exact cont_joint (fun (g : G k n) y => Φ (g * j y) * dl y)
        ((hΦ.comp (continuous_fst.mul (hj.comp continuous_snd))).mul (continuous_dl₃.comp continuous_snd)) hκ
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((integrable_ex0_dl_mul hκ).norm.const_mul B)
      (Eventually.of_forall fun x => norm_ex0_mul_dl_le (fun y => Φ (g * j y)) B (fun y => hB _) _ x)
  · simp only [mul_assoc, hQ γ _ hγ]
  · simp only [mul_assoc, hZ x _]

end GeneralLinearForms.GodementJacquet.ConvolutionIntegralBound
