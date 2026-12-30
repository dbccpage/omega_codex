import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralSmooth.ExponentialDecay
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff ComplexOrder Topology Nat
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGaloisProofs.FiberIntegralSmoothness
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.ThetaIntegralHolomorphy
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {m : ℕ}

section clm
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem contDiffOn_continuousLinearMap_comp (L : F →L[ℝ] G) {f : E → F} {s : Set E} (h : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x => L (f x)) s := L.contDiff.comp_contDiffOn h
theorem clm_cont (L : F →L[ℝ] G) {f : E → F} {s : Set E} (h : ContinuousOn f s) :
    ContinuousOn (fun x => L (f x)) s := L.continuous.comp_continuousOn h
end clm

theorem contDiffOn_section_snd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X.H × X.H → F}
    (hf : ContDiffOn ℝ ∞ f (C2 X)) {x : X.H} (hx : x ∈ X.cone) : ContDiffOn ℝ ∞ (fun x' => f (x, x')) X.cone :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx' => ⟨hx, hx'⟩

theorem cont_x' (s : ℂ) {Ω : TwoVariableForm X m} (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (C2 X)) {x : X.H}
    (hx : x ∈ X.cone) (w : Fin m → X.H) (d : X.δ) :
    ContinuousOn (fun x' => kernelIntegrand X s (raw X Ω) x a w x' d) X.cone := by
  exact (contDiffOn_section_snd X (contDiffOn_kig X s a hΩ w d) hx).continuousOn

section
variable (s : ℂ) {Ω : TwoVariableForm X m} {a : FiniteAdelicGeneralLinear₂ K N} (hΩ : ContDiffOn ℝ ∞ (Ω a) (C2 X))
  (Lv : ((Fin m → X.ι) → X.δ → ℂ) →L[ℝ] (X.H [⋀^Fin m]→L[ℝ] (X.δ → ℂ))) (hLv : ∀ f, Lv (EvalOnBasisTuples X m f) = f)
include hΩ hLv

theorem contDiffOn_BA_left {x' : X.H} (hx' : x' ∈ X.cone) : ContDiffOn ℝ ∞ (fun x => BundledFibreKernel X s Ω a x x') X.cone := by
  have hco : ContDiffOn ℝ ∞ (co X s Ω a x') X.cone :=
    contDiffOn_pi.mpr fun t => contDiffOn_pi.mpr fun d => contDiffOn_section_fst X (contDiffOn_kig X s a hΩ (fun i => X.e (t i)) d) hx'
  exact (contDiffOn_continuousLinearMap_comp Lv hco).congr fun x _ => BA_eq_of_left_inverse X s Ω a Lv hLv x x'

theorem continuousOn_BA_right {x : X.H} (hx : x ∈ X.cone) : ContinuousOn (fun x' => BundledFibreKernel X s Ω a x x') X.cone := by
  have hco : ContinuousOn (fun x' => co X s Ω a x' x) X.cone := by
    refine continuousOn_pi.mpr fun t => continuousOn_pi.mpr fun d => ?_
    exact cont_x' X s a hΩ hx (fun i => X.e (t i)) d
  have h1 := clm_cont (F := (Fin m → X.ι) → X.δ → ℂ) (G := X.H [⋀^Fin m]→L[ℝ] (X.δ → ℂ)) Lv hco
  exact h1.congr fun x' _ => BA_eq_of_left_inverse X s Ω a Lv hLv x x'
end

theorem dom_bound {s : ℂ} {P M : ℕ} {x₀ : X.H} {c : ℝ} (hx₀ : x₀ ∈ X.cone) (hK : KernelBoundsAtPoint X s P x₀ c)
    {Ω : TwoVariableForm X m} {a : FiniteAdelicGeneralLinear₂ K N} (hΩ : ContDiffOn ℝ ∞ (Ω a) (C2 X))
    (hG : ∀ k : ℕ, ∃ (C : ℝ) (L : ℕ), ∀ᶠ x in nhds x₀, ∀ x' ∈ X.cone,
      ‖iteratedFDeriv ℝ k (fun y => Ω a (y, x')) x‖ ≤ C * X.sz x' ^ M * (1 + ‖x'‖) ^ L) (hc : 0 < c)
    (Lv : ((Fin m → X.ι) → X.δ → ℂ) →L[ℝ] (X.H [⋀^Fin m]→L[ℝ] (X.δ → ℂ))) (hLv : ∀ f, Lv (EvalOnBasisTuples X m f) = f)
    (hI : IntegrableOn (fun x' => X.sz x' ^ (P + M) * X.detProduct₂ x' ^ s.re * Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i))
      X.cone) (k : ℕ) :
    ∃ b : X.H → ℝ, Integrable b (volume.restrict X.cone) ∧ ∀ᶠ x in nhds x₀, ∀ᵐ x' ∂(volume.restrict X.cone),
      ‖iteratedFDeriv ℝ k (fun x => BundledFibreKernel X s Ω a x x') x‖ ≤ b x' := by
  have hW : ∀ y ∈ X.cone, 0 ≤ IntegrandWeight X s c P M y := fun y hy => by
    have := sz_pos X y; have := Wk_nonneg X s c hy; unfold IntegrandWeight; positivity
  obtain ⟨C, L, hC0, h⟩ := (derivBounded_bundledFibreKernel X hx₀ hK hΩ hG Lv hLv).unif hW (fun y _ => rho_ge X y) k
  refine ⟨fun x' => C * (L ! * (2 / c) ^ L * Real.exp (c / 2)) *
    (X.sz x' ^ (P + M) * X.detProduct₂ x' ^ s.re * Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i)), hI.const_mul _, ?_⟩
  filter_upwards [h] with x hx
  filter_upwards [ae_restrict_mem (ArtinGaloisProofs.z6quo.cone_meas X)] with x' hx'
  refine (hx x' hx' k le_rfl).trans ?_
  have hT := norm_le_tr X hx'
  have hT0 : 0 ≤ ∑ σ, ∑ i, x' σ i i := (norm_nonneg _).trans hT
  have hab := absorb hc L hT0
  have hρ : rho X x' ^ L ≤ (1 + ∑ σ, ∑ i, x' σ i i) ^ L :=
    pow_le_pow_left₀ (zero_le_one.trans (rho_ge X x')) (by unfold rho; linarith) L
  have key : rho X x' ^ L * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) ≤
      (L ! * (2 / c) ^ L * Real.exp (c / 2)) * Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i) :=
    (mul_le_mul_of_nonneg_right hρ (Real.exp_pos _).le).trans hab
  have hD : 0 ≤ X.detProduct₂ x' ^ s.re := Real.rpow_nonneg (ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx').le _
  have hS : 0 ≤ X.sz x' ^ P * X.sz x' ^ M := by have := sz_pos X x'; positivity
  unfold IntegrandWeight DetExpTraceWeight
  calc C * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (X.sz x' ^ P * X.sz x' ^ M)) * rho X x' ^ L
      = (C * X.detProduct₂ x' ^ s.re * (X.sz x' ^ P * X.sz x' ^ M)) *
          (rho X x' ^ L * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) := by ring
    _ ≤ (C * X.detProduct₂ x' ^ s.re * (X.sz x' ^ P * X.sz x' ^ M)) *
          ((L ! * (2 / c) ^ L * Real.exp (c / 2)) * Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i)) :=
        mul_le_mul_of_nonneg_left key (mul_nonneg (mul_nonneg hC0 hD) hS)
    _ = _ := by rw [pow_add]; ring
end ArtinGaloisProofs.FiberIntegralSmoothness
