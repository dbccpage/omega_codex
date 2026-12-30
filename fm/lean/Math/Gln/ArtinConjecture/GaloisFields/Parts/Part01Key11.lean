import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key09
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BoundedMeasurableKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.Kd

variable {k : Type} [Field k] [NumberField k] {r : ℕ} [IsTotallyComplex k]

theorem integrableOn_shift (Z : Fix k r) {F : RamanujanSelberg.G k r → ℂ} (c : RamanujanSelberg.G k r) {T : Set (RamanujanSelberg.G k r)} (hTm : MeasurableSet T)
    (h : IntegrableOn F (c • T) Z.μ) : IntegrableOn (fun h => F (c * h)) T Z.μ := by
  haveI := Z.h
  rw [← integrable_indicator_iff hTm]
  have h2 := ((integrable_indicator_iff (hTm.const_smul c)).2 h).comp_mul_left c
  have e : T.indicator (fun h => F (c * h)) = fun t => (c • T).indicator F (c * t) := by
    funext h
    by_cases hh : h ∈ T
    · rw [indicator_of_mem hh, indicator_of_mem (show c * h ∈ c • T from smul_mem_smul_set hh)]
    · rw [indicator_of_notMem hh, indicator_of_notMem (show c * h ∉ c • T from fun hc => hh (smul_mem_smul_set_iff.1 hc))]
  rw [e]
  exact h2

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem growth (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {n : ℕ} (m : Fin n → Dat k → ℂ) {β : Fin n → RamanujanSelberg.G k r → ℂ}
    (hβ : ∀ i, IsAdelicTestFunction₂ Sg (β i)) (x : Dat k) (τ : ℂ) {e : RamanujanSelberg.G k r → ℂ}
    (hmod : ∀ Ω : Set (RamanujanSelberg.G k r), IsCompact Ω → ∃ A C : ℝ, ∀ a ∈ Ω, ∀ g, IsArchimedeanElement g →
      IntegrableOn (fun h => e (a * g * h)) Ω Z.μ ∧ ∫ h in Ω, ‖e (a * g * h)‖ ∂Z.μ ≤ C * htI g ^ A) :
    ∀ Ω : Set (RamanujanSelberg.G k r), IsCompact Ω → ∃ A : ℝ, ∀ l, ∃ C : ℝ, ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ g, IsArchimedeanElement g →
      ‖der l (cv Z.μ (ConvolutionCombination Z m β x e) (PS m β x τ)) (a * g * b)‖ ≤ C * htI g ^ A := by
  intro Ω hΩ
  haveI := Z.h
  haveI : T2Space (RamanujanSelberg.Ad k) := by first | exact (GT.San.Xi (K := k)).symm.t2Space | infer_instance
  haveI : SecondCountableTopology (RamanujanSelberg.Ad k) := by
    first | exact (GT.San.Xi (K := k)).secondCountableTopology | infer_instance
  haveI : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstance
  haveI : T2Space (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := Pi.t2Space
  haveI : T2Space (RamanujanSelberg.G k r) := by first | exact Units.instT2Space | infer_instance
  haveI : SecondCountableTopology (RamanujanSelberg.G k r) := by first | exact SymplecticTransfer.glSecondCountable | infer_instance
  haveI : LocallyCompactSpace (RamanujanSelberg.G k r) := by first | exact SymplecticTransfer.gl_closedEmb.locallyCompactSpace | infer_instance
  haveI : BorelSpace (RamanujanSelberg.G k r) := by first | exact ⟨rfl⟩ | infer_instance
  have he := locInt Z hmod
  have hψc := hasCompactSupport_combinedKernel m hβ x τ
  have hψs := aSmo_PS m hβ x τ
  have hUc := continuous_UU Z m hβ x he
  set ψ := PS m β x τ
  set T : Set (RamanujanSelberg.G k r) := (tsupport ψ)⁻¹ with hTdef
  have hT : IsCompact T := hψc.isCompact.inv
  set Ti : Fin n → Set (RamanujanSelberg.G k r) := fun i => (tsupport (fun y => β i y⁻¹))⁻¹ with hTidef
  have hTi : ∀ i, IsCompact (Ti i) := fun i => (testFunction_hasCompactSupport_comp_inv (hβ i)).isCompact.inv
  set T' : Set (RamanujanSelberg.G k r) := ⋃ i, Ti i
  have hT' : IsCompact T' := isCompact_iUnion hTi
  set Ω1 : Set (RamanujanSelberg.G k r) := Ω * T
  have hΩ1 : IsCompact Ω1 := hΩ.mul hT
  set Ω2 : Set (RamanujanSelberg.G k r) := Ω ∪ Ω1 * T'
  have hΩ2 : IsCompact Ω2 := hΩ.union (hΩ1.mul hT')
  obtain ⟨A, C, hAC⟩ := hmod Ω2 hΩ2
  choose Mi hMi using fun i => (testFunction_continuous_comp_inv (hβ i)).bounded_above_of_compact_support (testFunction_hasCompactSupport_comp_inv (hβ i))
  have hMi0 : ∀ i, 0 ≤ Mi i := fun i => (norm_nonneg _).trans (hMi i 1)
  set S0 : ℝ := ∑ i, ‖m i x‖ * Mi i
  have hUU : ∀ a ∈ Ω, ∀ g, IsArchimedeanElement g → ∀ c ∈ Ω1, ‖ConvolutionCombination Z m β x e (a * g * c)‖ ≤ S0 * (C * htI g ^ A) := by
    intro a ha g hg c hc
    have ha2 : a ∈ Ω2 := Or.inl ha
    obtain ⟨hint, hbd⟩ := hAC a ha2 g hg
    have hsub : ∀ i, c • Ti i ⊆ Ω2 := fun i y hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      exact Or.inr (Set.mul_mem_mul hc (mem_iUnion.2 ⟨i, hz⟩))
    have hterm : ∀ i, ‖m i x * cv Z.μ e (fun y => β i y⁻¹) (a * g * c)‖ ≤ ‖m i x‖ * Mi i * (C * htI g ^ A) := by
      intro i
      have hTm : MeasurableSet (Ti i) := (hTi i).isClosed.measurableSet
      have hi : IntegrableOn (fun h => e (a * g * c * h)) (Ti i) Z.μ := by
        have := integrableOn_shift Z (F := fun h => e (a * g * h)) c hTm (hint.mono_set (hsub i))
        simp only [mul_assoc] at this ⊢
        exact this
      have h1 := norm_convolution_le_mul_setIntegral Z e (fun y => β i y⁻¹) (hMi i) (subset_refl _) hTm (a * g * c) hi
      have h2 : ∫ h in Ti i, ‖e (a * g * c * h)‖ ∂Z.μ = ∫ h in c • Ti i, ‖e (a * g * h)‖ ∂Z.μ := by
        have := shift Z (fun h => ‖e (a * g * h)‖) c hTm
        simp only [mul_assoc] at this ⊢
        exact this
      have h3 : ∫ h in c • Ti i, ‖e (a * g * h)‖ ∂Z.μ ≤ ∫ h in Ω2, ‖e (a * g * h)‖ ∂Z.μ :=
        setIntegral_mono_set hint.norm (Eventually.of_forall fun _ => norm_nonneg _) (hsub i).eventuallyLE
      rw [norm_mul, mul_assoc (‖m i x‖)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖cv Z.μ e (fun y => β i y⁻¹) (a * g * c)‖ ≤ Mi i * ∫ h in Ti i, ‖e (a * g * c * h)‖ ∂Z.μ := h1
        _ ≤ Mi i * (C * htI g ^ A) := by
          rw [h2]; exact mul_le_mul_of_nonneg_left (h3.trans hbd) (hMi0 i)
    calc ‖ConvolutionCombination Z m β x e (a * g * c)‖ ≤ ∑ i, ‖m i x * cv Z.μ e (fun y => β i y⁻¹) (a * g * c)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖m i x‖ * Mi i * (C * htI g ^ A) := Finset.sum_le_sum fun i _ => hterm i
      _ = S0 * (C * htI g ^ A) := by rw [← Finset.sum_mul]
  refine ⟨A, fun l => ?_⟩
  have hcl := hasCompactSupport_derl Pt_cont (fun a => p_zero (Pt_add a)) hψc l
  obtain ⟨Ml, hMl⟩ := (hψs l).1.bounded_above_of_compact_support hcl
  have hMl0 : 0 ≤ Ml := (norm_nonneg _).trans (hMl 1)
  refine ⟨Ml * (Z.μ.real T * (S0 * C)), fun a ha b hb g hg => ?_⟩
  rw [der_eq, derl_cv_eq_cv_derl hUc.locallyIntegrable Pt_cont Pt_add hψs hψc l]
  have hTm : MeasurableSet T := hT.isClosed.measurableSet
  have hsupp : (tsupport (iteratedFlowDeriv Pt l ψ))⁻¹ ⊆ T :=
    Set.inv_subset_inv.2 (tsupport_derl_subset Pt_cont (fun a => p_zero (Pt_add a)) ψ l)
  have hi : IntegrableOn (fun h => ConvolutionCombination Z m β x e (a * g * b * h)) T Z.μ :=
    ContinuousOn.integrableOn_compact hT (hUc.comp (continuous_const.mul continuous_id)).continuousOn
  have h1 := norm_convolution_le_mul_setIntegral Z (ConvolutionCombination Z m β x e) (iteratedFlowDeriv Pt l ψ) hMl hsupp hTm (a * g * b) hi
  have h2 : ∫ h in T, ‖ConvolutionCombination Z m β x e (a * g * b * h)‖ ∂Z.μ ≤ ∫ _ in T, S0 * (C * htI g ^ A) ∂Z.μ :=
    setIntegral_mono_on hi.norm (ContinuousOn.integrableOn_compact hT continuousOn_const) hTm fun h hh => by
      have := hUU a ha g hg (b * h) (Set.mul_mem_mul hb hh)
      simp only [mul_assoc] at this ⊢
      exact this
  rw [setIntegral_const, smul_eq_mul] at h2
  calc _ ≤ Ml * ∫ h in T, ‖ConvolutionCombination Z m β x e (a * g * b * h)‖ ∂Z.μ := h1
    _ ≤ Ml * (Z.μ.real T * (S0 * (C * htI g ^ A))) := mul_le_mul_of_nonneg_left h2 hMl0
    _ = Ml * (Z.μ.real T * (S0 * C)) * htI g ^ A := by ring

end ArtinGaloisProofs.BoundedMeasurableKey
