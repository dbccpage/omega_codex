import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.IntegrandComponents
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.ThetaIntegralHolomorphy
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {m : ℕ}

theorem contDiffOn_kig (s : ℂ) {Ω : TwoVariableForm X m} (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (C2 X)) (w : Fin m → X.H) (d : X.δ) :
    ContDiffOn ℝ ∞ (fun p : X.H × X.H => kernelIntegrand X s (raw X Ω) p.1 a w p.2 d) (C2 X) := by
  refine ContDiffOn.congr ?_ (fun p _ => kernelIntegrand_component X s Ω p.1 a w p.2 d)
  have hdet : ∀ τ : Equiv.Perm (X.ι ⊕ Fin m), ContDiffOn ℝ ∞ (fun p : X.H × X.H =>
      (Matrix.of fun i j : X.ι => X.du p.1 p.2 1 (FibreArgumentVectors X w (τ (.inl i))) j.1 j.2.1 j.2.2).det) (C2 X) := fun τ =>
    contDiffOn_det₂ (A := fun p : X.H × X.H => Matrix.of fun i j : X.ι => X.du p.1 p.2 1 (FibreArgumentVectors X w (τ (.inl i))) j.1 j.2.1 j.2.2)
      fun i j => matrixContDiffOn_du X (FibreArgumentVectors X w (τ (.inl i))) j.1 j.2.1 j.2.2
  have hQO : ∀ τ : Equiv.Perm (X.ι ⊕ Fin m), ContDiffOn ℝ ∞ (fun p : X.H × X.H =>
      ∑ b, X.Q p.1 p.2 1 d b * Ω a (p.1, p.2) (fun i => FibreArgumentVectors X w (τ (.inr i))) b) (C2 X) := fun τ =>
    ContDiffOn.sum fun b _ => (contDiffOn_Q_entry X d b).mul (contDiffOn_form_apply X a hΩ _ b)
  exact ((contDiffOn_kc X s).mul contDiffOn_const).mul (ContDiffOn.sum fun τ _ => (contDiffOn_const.mul (hdet τ)).mul (hQO τ))

theorem det_cont {β : Type} [TopologicalSpace β] {A : β → Matrix X.ι X.ι ℂ} (hA : ∀ i j, Continuous fun v => A v i j) :
    Continuous fun v => (A v).det := by
  simp only [Matrix.det_apply']
  exact continuous_finset_sum _ fun σ _ => continuous_const.mul (continuous_finset_prod _ fun i _ => hA (σ i) i)

theorem continuous_kernelIntegrand_vectors (s : ℂ) (Ω : TwoVariableForm X m) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) (x' : X.H) :
    Continuous fun v : Fin m → X.H => kernelIntegrand X s (raw X Ω) x a v x' := by
  refine continuous_pi fun d => ?_
  simp only [kernelIntegrand_component]
  have hW : ∀ k, Continuous fun v : Fin m → X.H => FibreArgumentVectors X v k := by
    intro k
    rcases k with k | k
    · exact continuous_const
    · exact (continuous_apply k).prodMk continuous_const
  refine continuous_const.mul (continuous_finset_sum _ fun τ _ => ?_)
  refine (continuous_const.mul (det_cont X fun i j => ?_)).mul (continuous_finset_sum _ fun b _ => ?_)
  · exact ((LinearMap.proj (R := ℝ) (φ := fun _ : X.ι => ℂ) j).comp (duL X x x')).continuous_of_finiteDimensional.comp
      (hW _)
  · exact continuous_const.mul ((continuous_apply b).comp ((map_continuous (Ω a (x, x'))).comp
      (continuous_pi fun i => hW _)))

def BundledFibreKernel (s : ℂ) (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) (x x' : X.H) : X.H [⋀^Fin m]→L[ℝ] (X.δ → ℂ) :=
  { (c0 X s m x x' • fixLeftPullback (FibreIntegrandAlternation X x x' (X.Q x x' 1) (Ω a (x, x'))) (fun i => ((0 : X.H), X.e i))
      (LinearMap.inl ℝ X.H X.H) : X.H [⋀^Fin m]→ₗ[ℝ] (X.δ → ℂ)) with
    cont := by
      refine (continuous_kernelIntegrand_vectors X s Ω x a x').congr fun v => ?_
      show _ = (c0 X s m x x' • fixLeftPullback (FibreIntegrandAlternation X x x' (X.Q x x' 1) (Ω a (x, x')))
          (fun i => ((0 : X.H), X.e i)) (LinearMap.inl ℝ X.H X.H) : X.H [⋀^Fin m]→ₗ[ℝ] (X.δ → ℂ)) v
      rw [AlternatingMap.smul_apply, fixLeftPullback_apply, kernelIntegrand_eq_smul_alternation]
      rfl }

theorem BA_apply_eq_kig (s : ℂ) (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) (x x' : X.H) (v : Fin m → X.H) :
    BundledFibreKernel X s Ω a x x' v = kernelIntegrand X s (raw X Ω) x a v x' := by
  show (c0 X s m x x' • fixLeftPullback (FibreIntegrandAlternation X x x' (X.Q x x' 1) (Ω a (x, x'))) (fun i => ((0 : X.H), X.e i))
      (LinearMap.inl ℝ X.H X.H) : X.H [⋀^Fin m]→ₗ[ℝ] (X.δ → ℂ)) v = _
  rw [AlternatingMap.smul_apply, fixLeftPullback_apply, kernelIntegrand_eq_smul_alternation]
  rfl

def EvalOnBasisTuples (m : ℕ) : (X.H [⋀^Fin m]→L[ℝ] (X.δ → ℂ)) →ₗ[ℝ] ((Fin m → X.ι) → X.δ → ℂ) where
  toFun f t := f (fun i => X.e (t i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Ev_inj : Function.Injective (EvalOnBasisTuples X m) := by
  intro f g h
  have hm : f.toAlternatingMap.toMultilinearMap = g.toAlternatingMap.toMultilinearMap :=
    Module.Basis.ext_multilinear (fun _ => bE X) fun v => by
      simp only [equivarianceBasis_apply]
      exact congrFun h v
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact congrArg (fun F : MultilinearMap ℝ (fun _ : Fin m => X.H) (X.δ → ℂ) => F v) hm

theorem Ev_left : ∃ L : ((Fin m → X.ι) → X.δ → ℂ) →L[ℝ] (X.H [⋀^Fin m]→L[ℝ] (X.δ → ℂ)), ∀ f, L (EvalOnBasisTuples X m f) = f := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (EvalOnBasisTuples X m) (LinearMap.ker_eq_bot.mpr (Ev_inj X))
  exact ⟨LinearMap.toContinuousLinearMap g, fun f => LinearMap.congr_fun hg f⟩

def co (s : ℂ) (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) (x' x : X.H) : (Fin m → X.ι) → X.δ → ℂ :=
  fun t d => kernelIntegrand X s (raw X Ω) x a (fun i => X.e (t i)) x' d

theorem BA_eq_of_left_inverse (s : ℂ) (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) (Lv : ((Fin m → X.ι) → X.δ → ℂ) →L[ℝ] (X.H [⋀^Fin m]→L[ℝ] (X.δ → ℂ)))
    (hLv : ∀ f, Lv (EvalOnBasisTuples X m f) = f) (x x' : X.H) : BundledFibreKernel X s Ω a x x' = Lv (co X s Ω a x' x) := by
  rw [← hLv (BundledFibreKernel X s Ω a x x')]
  congr 1
  funext t d
  show BundledFibreKernel X s Ω a x x' (fun i => X.e (t i)) d = _
  rw [BA_apply_eq_kig]
  rfl
end ArtinGaloisProofs.FiberIntegralSmoothness
