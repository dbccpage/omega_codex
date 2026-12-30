import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.KernelDerivativeBound
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
open scoped Classical ContDiff ComplexOrder Nat
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem norm_kernelWedgeComponent_le (s : ℂ) {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (b : X.δ) (z : X.H × X.H)
    {A B Wm : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hWm : 0 ≤ Wm)
    (hA : ∀ c q, ‖kf X s b c z q‖ ≤ A * ∏ k, ‖q k‖) (hB : ∀ c q, ‖gf X Ω a c z q‖ ≤ B * ∏ k, ‖q k‖)
    (W : Fin (Fintype.card X.ι + n) → X.H × X.H) (hW : ∀ k, ‖W k‖ ≤ Wm) :
    ‖KernelWedgeComponent X s Ω a b z W‖ ≤ Fintype.card X.δ * ((Fintype.card X.ι + n) ! *
      (A * Wm ^ Fintype.card X.ι * (B * Wm ^ n))) := by
  unfold KernelWedgeComponent
  refine (norm_sum_le _ _).trans ?_
  calc ∑ c, ‖signedPermutationSum (pr (ContinuousLinearMap.mul ℝ ℂ) (kf X s b c z) (gf X Ω a c z)) W‖
      ≤ ∑ _c : X.δ, ((Fintype.card X.ι + n) ! * (A * Wm ^ Fintype.card X.ι * (B * Wm ^ n))) :=
        Finset.sum_le_sum fun c _ => norm_asum_le_factorial_mul X _ W _ fun σ =>
          norm_pr_mul_le X _ _ A B Wm (hA c) (hB c) hA0 hB0 hWm (W ∘ σ) fun k => hW _
    _ = _ := by simp

theorem Sfd_bd (s : ℂ) {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone))
    (b : X.δ) {x x' : X.H} (hz : (x, x') ∈ X.cone ×ˢ X.cone) (h : X.H)
    {A B A' B' Wm : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA0' : 0 ≤ A') (hB0' : 0 ≤ B') (hWm : 0 ≤ Wm)
    (hA : ∀ c q, ‖kf X s b c (x, x') q‖ ≤ A * ∏ k, ‖q k‖) (hB : ∀ c q, ‖gf X Ω a c (x, x') q‖ ≤ B * ∏ k, ‖q k‖)
    (hA' : ∀ c q, ‖fderiv ℝ (kf X s b c) (x, x') (0, h) q‖ ≤ A' * ∏ k, ‖q k‖)
    (hB' : ∀ c q, ‖fderiv ℝ (gf X Ω a c) (x, x') (0, h) q‖ ≤ B' * ∏ k, ‖q k‖)
    (W : Fin (Fintype.card X.ι + n) → X.H × X.H) (hW : ∀ k, ‖W k‖ ≤ Wm) :
    ‖fderiv ℝ (fun y' => KernelWedgeComponent X s Ω a b (x, y') W) x' h‖ ≤ Fintype.card X.δ * ((Fintype.card X.ι + n) ! *
      (A' * Wm ^ Fintype.card X.ι * (B * Wm ^ n) + A * Wm ^ Fintype.card X.ι * (B' * Wm ^ n))) := by
  rw [pa2 X (F := fun z => KernelWedgeComponent X s Ω a b z W) (differentiableAt_Sf_apply X s Ω a hΩ b hz W), fderiv_Sf_eq_sum_fderiv_asum X s Ω a hΩ b hz W]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ c, ‖fderiv ℝ (fun z => signedPermutationSum (pr (ContinuousLinearMap.mul ℝ ℂ) (kf X s b c z) (gf X Ω a c z)) W)
        (x, x') (0, h)‖
      ≤ ∑ _c : X.δ, ((Fintype.card X.ι + n) ! *
          (A' * Wm ^ Fintype.card X.ι * (B * Wm ^ n) + A * Wm ^ Fintype.card X.ι * (B' * Wm ^ n))) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [fderiv_alternatingSum_product _ (kf_diff X s b c hz) (differentiableAt_gf X Ω a hΩ c hz)]
        refine norm_asum_le_factorial_mul X _ W _ fun σ => (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact norm_pr_mul_le X _ _ A' B Wm (hA' c) (hB c) hA0' hB0 hWm (W ∘ σ) fun k => hW _
        · exact norm_pr_mul_le X _ _ A B' Wm (hA c) (hB' c) hA0 hB0' hWm (W ∘ σ) fun k => hW _
    _ = _ := by simp

end ArtinGaloisProofs.FiberIntegralDerivative
