import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.ComponentExteriorDerivative
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem differentiableAt_asum_pr_mul {i j : ℕ} {f : X.H × X.H → (X.H × X.H) [⋀^Fin i]→L[ℝ] ℂ}
    {g : X.H × X.H → (X.H × X.H) [⋀^Fin j]→L[ℝ] ℂ} {z : X.H × X.H}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (W : Fin (i + j) → X.H × X.H) :
    DifferentiableAt ℝ (fun z => signedPermutationSum (pr (ContinuousLinearMap.mul ℝ ℂ) (f z) (g z)) W) z := by
  simp only [signedPermutationSum, pr, ContinuousLinearMap.mul_apply']
  refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_smul ?_ _
  exact (hf.hasFDerivAt.continuousAlternatingMap_apply_const _).differentiableAt.mul
    (hg.hasFDerivAt.continuousAlternatingMap_apply_const _).differentiableAt

theorem differentiableAt_Sf_apply (s : ℂ) {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone))
    (b : X.δ) {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) (W : Fin (Fintype.card X.ι + n) → X.H × X.H) :
    DifferentiableAt ℝ (fun z => KernelWedgeComponent X s Ω a b z W) z := by
  simp only [KernelWedgeComponent]
  exact DifferentiableAt.fun_sum fun c _ => differentiableAt_asum_pr_mul X (kf_diff X s b c hz) (differentiableAt_gf X Ω a hΩ c hz) W

theorem fderiv_Sf_eq_sum_fderiv_asum (s : ℂ) {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone))
    (b : X.δ) {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) (W : Fin (Fintype.card X.ι + n) → X.H × X.H)
    (h : X.H × X.H) : fderiv ℝ (fun z => KernelWedgeComponent X s Ω a b z W) z h =
      ∑ c, fderiv ℝ (fun z => signedPermutationSum (pr (ContinuousLinearMap.mul ℝ ℂ) (kf X s b c z) (gf X Ω a c z)) W) z h := by
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun c _ =>
    (differentiableAt_asum_pr_mul X (kf_diff X s b c hz) (differentiableAt_gf X Ω a hΩ c hz) W).hasFDerivAt
  simp only [KernelWedgeComponent]
  rw [hs.fderiv]
  simp

theorem pa1 {F : X.H × X.H → ℂ} {x x' : X.H} (hF : DifferentiableAt ℝ F (x, x')) (h : X.H) :
    fderiv ℝ (fun y => F (y, x')) x h = fderiv ℝ F (x, x') (h, 0) := by
  have h1 : HasFDerivAt (fun y : X.H => (y, x')) (ContinuousLinearMap.inl ℝ X.H X.H) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const x' x)
  rw [show (fun y => F (y, x')) = F ∘ fun y => (y, x') from rfl, (hF.hasFDerivAt.comp x h1).fderiv]
  simp

theorem pa2 {F : X.H × X.H → ℂ} {x x' : X.H} (hF : DifferentiableAt ℝ F (x, x')) (h : X.H) :
    fderiv ℝ (fun y => F (x, y)) x' h = fderiv ℝ F (x, x') (0, h) := by
  have h1 : HasFDerivAt (fun y : X.H => (x, y)) (ContinuousLinearMap.inr ℝ X.H X.H) x' :=
    (hasFDerivAt_const x x').prodMk (hasFDerivAt_id x')
  rw [show (fun y => F (x, y)) = F ∘ fun y => (x, y) from rfl, (hF.hasFDerivAt.comp x' h1).fderiv]
  simp

theorem rem_nat {m : ℕ} (v : Fin (m + 1) → X.H) (i : Fin (m + 1)) :
    @Fin.removeNth (Fintype.card X.ι + m) (fun _ => X.H × X.H) (Fin.natAdd (Fintype.card X.ι) i) (AppendedPairVectors X v) =
      AppendedPairVectors X (Fin.removeNth i v) := by
  funext k
  refine Fin.addCases (fun r => ?_) (fun l => ?_) k
  · have e : (Fin.natAdd (Fintype.card X.ι) i).succAbove (Fin.castAdd m r) = Fin.castAdd (m + 1) r := by
      ext; simp only [Fin.succAbove]
      split_ifs with hh <;>
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd, Fin.val_succ] at hh ⊢ <;> omega
    rw [Fin.removeNth_apply, e]
    simp [AppendedPairVectors, Fin.append_left]
  · have e : (Fin.natAdd (Fintype.card X.ι) i).succAbove (Fin.natAdd (Fintype.card X.ι) l) =
        Fin.natAdd (Fintype.card X.ι) (i.succAbove l) := by
      ext; simp only [Fin.succAbove]
      split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def] <;> omega
    rw [Fin.removeNth_apply, e]
    simp [AppendedPairVectors, Fin.append_right, Fin.removeNth_apply]

end ArtinGaloisProofs.FiberIntegralDerivative
