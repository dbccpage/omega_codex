import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.KernelFormPullback
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem contDiffAt_Psi_coordinateMap (s : ℂ) (b c : X.δ) {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) :
    ContDiffAt ℝ ⊤ (fun z => Psi X s b c (U X z)) z :=
  ((contDiffAt_Psi X s b c (coordinateMap_mem_openDomain X hz)).restrict_scalars ℝ).comp z (contDiffAt_coordinateMap X hz.1)

theorem contDiffAt_fderiv_U {z : X.H × X.H} (hz : z.1 ∈ X.cone) : ContDiffAt ℝ ∞ (fderiv ℝ (U X)) z :=
  (contDiffAt_coordinateMap X hz).fderiv_right le_top

theorem kf_diff (s : ℂ) (b c : X.δ) {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) :
    DifferentiableAt ℝ (kf X s b c) z :=
  DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap
    (((contDiffAt_Psi_coordinateMap X s b c hz).differentiableAt (by simp)).smul_const _)
    ((contDiffAt_fderiv_U X hz.1).differentiableAt (by simp))

theorem kf_closed (s : ℂ) (b c : X.δ) {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) :
    extDeriv (kf X s b c) z = 0 := by
  have hP : DifferentiableAt ℂ (Psi X s b c) (U X z) := (contDiffAt_Psi X s b c (coordinateMap_mem_openDomain X hz)).differentiableAt (by simp)
  have hω : DifferentiableAt ℝ (fun ζ => Psi X s b c ζ •
      (detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)) (U X z) :=
    (hP.restrictScalars ℝ).smul_const _
  have h := extDeriv_pullback (r := ⊤) hω (contDiffAt_coordinateMap X hz.1) (by simp [minSmoothness_of_isRCLikeNormedField])
  unfold kf
  rw [h, extDeriv_holo _ _ hP]
  ext v
  simp

theorem differentiableAt_gf {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone)) (c : X.δ)
    {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) : DifferentiableAt ℝ (gf X Ω a c) z :=
  (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ _ _ _ _
    (ContinuousLinearMap.proj c : (X.δ → ℂ) →L[ℝ] ℂ)).differentiableAt.comp z
    ((hΩ.contDiffAt (((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)).mem_nhds hz)).differentiableAt (by simp))

theorem fderiv_comp_apply {F : X.H × X.H → X.δ → ℂ} {z : X.H × X.H} (hF : DifferentiableAt ℝ F z) (c : X.δ)
    (h : X.H × X.H) : fderiv ℝ (fun x => F x c) z h = fderiv ℝ F z h c := by
  have := ((ContinuousLinearMap.proj c : (X.δ → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  exact congrArg (fun L => L h) this

theorem extDeriv_formComponent {m : ℕ} (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone)) (c : X.δ)
    {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) : extDeriv (gf X Ω a c) z = gf X (dΩ X Ω) a c z := by
  have hd : DifferentiableAt ℝ (Ω a) z :=
    (hΩ.contDiffAt (((ArtinGaloisProofs.StabilizerFiniteness.cone_open X).prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)).mem_nhds hz)).differentiableAt (by simp)
  ext v
  rw [extDeriv_apply (differentiableAt_gf X Ω a hΩ c hz), formComponent_apply]
  simp only [dΩ]
  rw [extDeriv_apply hd]
  simp only [Finset.sum_apply, Pi.smul_apply, formComponent_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hdi : DifferentiableAt ℝ (fun x => Ω a x (Fin.removeNth i v)) z :=
    (hd.hasFDerivAt.continuousAlternatingMap_apply_const (Fin.removeNth i v)).differentiableAt
  exact fderiv_comp_apply X hdi c (v i)

end ArtinGaloisProofs.FiberIntegralDerivative
