import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.KernelGrowth
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex MeasureTheory
open scoped Classical ContDiff ComplexOrder Nat
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem fderiv_pi_apply {F : X.H → X.δ → ℂ} {x : X.H} (hF : DifferentiableAt ℝ F x) (b : X.δ) (h : X.H) :
    fderiv ℝ F x h b = fderiv ℝ (fun y => F y b) x h := by
  have := ((ContinuousLinearMap.proj b : (X.δ → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  exact (congrArg (fun L => L h) this).symm

theorem differentiableAt_Sf_right (s : ℂ) {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone))
    (b : X.δ) {x x' : X.H} (hz : (x, x') ∈ X.cone ×ˢ X.cone) (W : Fin (Fintype.card X.ι + n) → X.H × X.H) :
    DifferentiableAt ℝ (fun y' => KernelWedgeComponent X s Ω a b (x, y') W) x' :=
  DifferentiableAt.comp (g := fun z => KernelWedgeComponent X s Ω a b z W) x' (differentiableAt_Sf_apply X s Ω a hΩ b hz W)
    ((differentiableAt_const x).prodMk differentiableAt_id)

theorem differentiableAt_Sf_left (s : ℂ) {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone))
    (b : X.δ) {x x' : X.H} (hz : (x, x') ∈ X.cone ×ˢ X.cone) (W : Fin (Fintype.card X.ι + n) → X.H × X.H) :
    DifferentiableAt ℝ (fun y => KernelWedgeComponent X s Ω a b (y, x') W) x :=
  DifferentiableAt.comp (g := fun z => KernelWedgeComponent X s Ω a b z W) x (differentiableAt_Sf_apply X s Ω a hΩ b hz W)
    (differentiableAt_id.prodMk (differentiableAt_const x'))

theorem differentiableAt_kernelIntegrand (s : ℂ) {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone))
    {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (w : Fin n → X.H) :
    DifferentiableAt ℝ (fun y => kernelIntegrand X s (raw X Ω) y a w x') x := by
  refine differentiableAt_pi.2 fun b => ?_
  have hev : (fun y => (((Fintype.card X.ι).factorial * n.factorial : ℕ) : ℂ)⁻¹ * KernelWedgeComponent X s Ω a b (y, x') (AppendedPairVectors X w))
      =ᶠ[nhds x] (fun y => kernelIntegrand X s (raw X Ω) y a w x' b) := by
    filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx] with y hy
    exact (kernelIntegrand_eq_kernelWedgeComponent X s Ω a hy hx' w b).symm
  exact ((differentiableAt_const _).mul (differentiableAt_Sf_left X s Ω a hΩ b ⟨hx, hx'⟩ _)).congr_of_eventuallyEq hev.symm

theorem ident (s : ℂ) {m : ℕ} (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone))
    {x x' : X.H} (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (v : Fin (m + 1) → X.H) :
    ∑ i : Fin (m + 1), ((-1 : ℂ) ^ (i : ℕ)) • fderiv ℝ (fun y => kernelIntegrand X s (raw X Ω) y a (Fin.removeNth i v) x') x (v i) =
      kernelIntegrand X s (raw X (dΩ X Ω)) x a v x' -
        ∑ j, fderiv ℝ (fun y' b => cG X m j * KernelWedgeComponent X s Ω a b (x, y') (VectorsWithOneRemoved X v j)) x' (X.e j) := by
  funext b
  have hG : ∀ j, DifferentiableAt ℝ (fun y' b => cG X m j * KernelWedgeComponent X s Ω a b (x, y') (VectorsWithOneRemoved X v j)) x' := fun j =>
    differentiableAt_pi.2 fun b => (differentiableAt_const _).mul (differentiableAt_Sf_right X s Ω a hΩ b ⟨hx, hx'⟩ _)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hL : ∀ i : Fin (m + 1), fderiv ℝ (fun y => kernelIntegrand X s (raw X Ω) y a (Fin.removeNth i v) x') x (v i) b =
      fderiv ℝ (fun y => kernelIntegrand X s (raw X Ω) y a (Fin.removeNth i v) x' b) x (v i) := fun i =>
    fderiv_pi_apply X (differentiableAt_kernelIntegrand X s Ω a hΩ hx hx' _) b (v i)
  have hR : ∀ j, fderiv ℝ (fun y' b => cG X m j * KernelWedgeComponent X s Ω a b (x, y') (VectorsWithOneRemoved X v j)) x' (X.e j) b =
      cG X m j * fderiv ℝ (fun y' => KernelWedgeComponent X s Ω a b (x, y') (VectorsWithOneRemoved X v j)) x' (X.e j) := fun j => by
    rw [fderiv_pi_apply X (hG j), fderiv_const_mul (differentiableAt_Sf_right X s Ω a hΩ b ⟨hx, hx'⟩ _)]
    rfl
  simp only [hL, hR]
  exact main_id X s Ω a hΩ hx hx' v b

end ArtinGaloisProofs.FiberIntegralDerivative
