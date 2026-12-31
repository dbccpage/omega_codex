import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Smoothing.CapelliConvolution
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliTwists.ReductionToRealGroup

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V uv)
open GeneralLinearForms.GodementJacquet.SmoothingBound (kc k0 kw good_k0 good_iteratedKernelDerivative continuous_dl₃)
open GeneralLinearForms.GodementJacquet.RealDeterminantSmooth (cap_R smo_apply_mul_of_smoothAt)

variable {n : ℕ}

theorem kc_apply_one (c : ℂ) (κ : V n → ℂ) (x : V n) : kc c κ x 1 = c * κ x := by
  show c * κ (uv ((1 : Matrix (Fin n) (Fin n) ℝ) * of x)) = c * κ x
  rw [Matrix.one_mul]; rfl

theorem e_uniq {A : Type} [Semiring A] (e e0 : A ≃+* ℝ) : e = e0 := by
  have h : (e : A →+* ℝ).comp (e0.symm : ℝ →+* A) = RingHom.id ℝ := Subsingleton.elim _ _
  refine RingEquiv.ext fun x => ?_
  have h2 : ((e : A →+* ℝ).comp (e0.symm : ℝ →+* A)) (e0 x) = e0 x := by rw [h]; rfl
  have h3 : ((e : A →+* ℝ).comp (e0.symm : ℝ →+* A)) (e0 x) = e (e0.symm (e0 x)) := rfl
  rw [← h2, h3, RingEquiv.symm_apply_apply]

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_r1 → St_lcR → St_lin → DifferentiationUnderIntegralGL → RealPlaceAdelicEmbedding → CapelliCommutesRightTranslation → CapelliAsIteratedDerivatives → RealConvolutionSmoothing := by
  intro _ h1 hlc hlin hdui hgl hcapc hcapi k _ _ _ n τ e Φ Φ' β hΦ hβ hβs hcv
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
  refine ⟨⟨hsm, fun w => ?_⟩, fun l hl' => ⟨hl'.1, hsm, fun u g => ?_⟩⟩
  · have hκ := (good_iteratedKernelDerivative (good_k0 hβ hβs) w).cpt
    have e1 : (fun g : G k n => wd w (fun x => Φ' (g * j x)) 1) =
        fun g => ∫ x, ex0 (fun y => Φ (g * j y) * GeneralLinearForms.GodementJacquet.SmoothingBound.dl y) x * kw w (k0 β) x ∂muM volume n n := by
      funext g
      rw [hcv' g, (smooth_convolution_compact_support hdui hl hβ hβs (hf g)).2 w 1]
      simp only [kc_apply_one]
      rfl
    rw [e1, ← continuousOn_univ]
    refine continuousOn_integral_of_compact_support hκ.2.1 ?_ fun g x _ hx => ?_
    · refine Continuous.continuousOn ?_
      exact cont_joint (fun (g : G k n) y => Φ (g * j y) * GeneralLinearForms.GodementJacquet.SmoothingBound.dl y)
        ((hΦ.comp (continuous_fst.mul (hj.comp continuous_snd))).mul (continuous_dl₃.comp continuous_snd)) hκ
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · have hs : IsSmoothOnRealGroup fun y => Φ (g * j y) := smo_apply_mul_of_smoothAt j hl'.2.1 g
    have he : ∀ x, capelli (MonoidHom.id _) u (fun y => Φ (g * j y)) x = (l.map (u + ·)).prod * (fun y => Φ (g * j y)) x := by
      intro x
      have h2 := hl'.2.2 u (g * j x)
      rw [cap_R j] at h2
      rw [cap_R (MonoidHom.id _)]
      simp only [MonoidHom.id_apply, map_mul, ← mul_assoc]
      exact h2
    have h3 := cap_convolution h1 hs hβ hdui hcapc hcapi u _ he 1
    rw [← hcv' g] at h3
    rw [cap_R j, h3, hcv g]
    simp only [one_mul]

end GeneralLinearForms.GodementJacquet.ConvolutionSmoothness
