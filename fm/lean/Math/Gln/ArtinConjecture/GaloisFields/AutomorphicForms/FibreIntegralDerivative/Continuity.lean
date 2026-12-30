import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.WedgeBound
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField Matrix Complex
open scoped Classical ContDiff ComplexOrder Nat
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem C2_open : IsOpen (X.cone ×ˢ X.cone) := (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).prod (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)

theorem contDiffAt_one_kf_apply (s : ℂ) (b c : X.δ) {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone)
    (q : Fin (Fintype.card X.ι) → X.H × X.H) : ContDiffAt ℝ 1 (fun z => kf X s b c z q) z := by
  have h1 : ContDiffAt ℝ 1 (fun z => Psi X s b c (U X z)) z := (contDiffAt_Psi_coordinateMap X s b c hz).of_le le_top
  have h2 : ContDiffAt ℝ 1 (fun z => (detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)
      (fun r => fderiv ℝ (U X) z (q r))) z :=
    ((detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ).toContinuousMultilinearMap.contDiff).contDiffAt.comp z
      (contDiffAt_pi.2 fun r => ((contDiffAt_fderiv_U X hz.1).of_le (by simp)).clm_apply contDiffAt_const)
  exact h1.mul h2

theorem contDiffAt_gf {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone)) (c : X.δ)
    {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) : ContDiffAt ℝ ∞ (gf X Ω a c) z := by
  set T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (X.H × X.H) (X.δ → ℂ) ℂ (Fin n)
    (ContinuousLinearMap.proj c : (X.δ → ℂ) →L[ℝ] ℂ)
  have h := T.contDiff.contDiffAt.comp z (hΩ.contDiffAt ((C2_open X).mem_nhds hz))
  exact h

theorem contDiffAt_gf_apply {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone)) (c : X.δ)
    {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) (q : Fin n → X.H × X.H) :
    ContDiffAt ℝ ∞ (fun z => gf X Ω a c z q) z :=
  (ContinuousAlternatingMap.apply ℝ (X.H × X.H) ℂ q).contDiff.contDiffAt.comp z (contDiffAt_gf X Ω a hΩ c hz)

theorem contDiffAt_one_Sf_apply (s : ℂ) {n : ℕ} (Ω : TwoVariableForm X n) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone))
    (b : X.δ) {z : X.H × X.H} (hz : z ∈ X.cone ×ˢ X.cone) (W : Fin (Fintype.card X.ι + n) → X.H × X.H) :
    ContDiffAt ℝ 1 (fun z => KernelWedgeComponent X s Ω a b z W) z := by
  simp only [KernelWedgeComponent, signedPermutationSum, pr, ContinuousLinearMap.mul_apply']
  refine ContDiffAt.sum fun c _ => ContDiffAt.sum fun σ _ => ContDiffAt.const_smul _ ?_
  exact (contDiffAt_one_kf_apply X s b c hz _).mul ((contDiffAt_gf_apply X Ω a hΩ c hz _).of_le (by simp))

theorem continuousOn_formComponent_extDeriv {m : ℕ} (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone)) (c : X.δ)
    (q : Fin (m + 1) → X.H × X.H) :
    ContinuousOn (fun z => gf X (dΩ X Ω) a c z q) (X.cone ×ˢ X.cone) := by
  have hR : ∀ z ∈ X.cone ×ˢ X.cone, gf X (dΩ X Ω) a c z q = ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) •
      fderiv ℝ (fun z => gf X Ω a c z (Fin.removeNth i q)) z (q i) := by
    intro z hz
    rw [← extDeriv_formComponent X Ω a hΩ c hz, extDeriv_apply (differentiableAt_gf X Ω a hΩ c hz)]
  refine ContinuousOn.congr ?_ hR
  refine continuousOn_finsetSum _ fun i _ => ContinuousOn.const_smul ?_ _
  have hcd : ContDiffOn ℝ ∞ (fun z => gf X Ω a c z (Fin.removeNth i q)) (X.cone ×ˢ X.cone) :=
    fun z hz => (contDiffAt_gf_apply X Ω a hΩ c hz _).contDiffWithinAt
  exact (hcd.continuousOn_fderiv_of_isOpen (C2_open X) (by simp)).clm_apply continuousOn_const

theorem Sfd_cont (s : ℂ) {m : ℕ} (Ω : TwoVariableForm X m) (a : FiniteAdelicGeneralLinear₂ K N) (hΩ : ContDiffOn ℝ ∞ (Ω a) (X.cone ×ˢ X.cone))
    (b : X.δ) {x : X.H} (hx : x ∈ X.cone) (W : Fin (Fintype.card X.ι + (m + 1)) → X.H × X.H) :
    ContinuousOn (fun x' => KernelWedgeComponent X s (dΩ X Ω) a b (x, x') W) X.cone := by
  have hin : Set.MapsTo (fun x' : X.H => (x, x')) X.cone (X.cone ×ˢ X.cone) := fun x' hx' => ⟨hx, hx'⟩
  have hc : ContinuousOn (fun z => KernelWedgeComponent X s (dΩ X Ω) a b z W) (X.cone ×ˢ X.cone) := by
    simp only [KernelWedgeComponent, signedPermutationSum, pr, ContinuousLinearMap.mul_apply']
    refine continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun σ _ => ContinuousOn.const_smul ?_ _
    refine ContinuousOn.mul ?_ (continuousOn_formComponent_extDeriv X Ω a hΩ c _)
    exact fun z hz => ((contDiffAt_one_kf_apply X s b c hz _).continuousAt).continuousWithinAt
  exact hc.comp (continuous_const.prodMk continuous_id).continuousOn hin

end ArtinGaloisProofs.FiberIntegralDerivative
