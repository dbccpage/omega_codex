import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.EigenfunctionModule
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key08
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Filter Topology Set
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SmoothingPreservesGood
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey

variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem good_smoothing (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (φ β : RamanujanSelberg.G k r → ℂ) (hφ : IsSmoothAutomorphicModerateGrowth φ) (hβ : IsAdelicTestFunction₂ Sg β) :
    IsSmoothAutomorphicModerateGrowth (Z.R β φ) := by
  have := Z.h
  have hφc : Continuous φ := (hφ.1 []).1
  have he : LocallyIntegrable φ Z.μ := hφc.locallyIntegrable
  have hs : IsSmoothAlongFlows Pt (fun y : RamanujanSelberg.G k r => β y⁻¹) := hβ.2.1
  have hc : HasCompactSupport (fun y : RamanujanSelberg.G k r => β y⁻¹) := hβ.2.2.1.comp_homeomorph (Homeomorph.inv _)
  have hR := smoothing_eq_convolution₂ Z β φ
  have hP0 : ∀ a : LieAlgebraBasisIndex k r, Pt a 0 = 1 := fun a => p_zero (Pt_add a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smo_iff_aSmo, hR]; exact aSmo_cv_of_hasCompactSupport he Pt_cont Pt_add hs hc
  · intro a g
    show ∫ h, β h * φ (a.1 * g * h) ∂Z.μ = ∫ h, β h * φ (g * h) ∂Z.μ
    simp_rw [mul_assoc, hφ.2.1 a]
  · obtain ⟨L, hL0, -, hL⟩ := hβ.2.2.2.1
    refine ⟨L, hL0, fun u hu hv g => ?_⟩
    refine R_mul_right Z β φ u (fun y => ?_) g
    have h1 := hL u hu hv y⁻¹
    simpa [mul_inv_rev] using h1
  · intro Ω hΩ
    have hT : IsCompact ((tsupport fun y : RamanujanSelberg.G k r => β y⁻¹)⁻¹) := IsCompact.inv hc
    have hTm : MeasurableSet ((tsupport fun y : RamanujanSelberg.G k r => β y⁻¹)⁻¹) := hT.isClosed.measurableSet
    obtain ⟨A, hA⟩ := hφ.2.2.2 (Ω ∪ Ω * (tsupport fun y : RamanujanSelberg.G k r => β y⁻¹)⁻¹) (hΩ.union (hΩ.mul hT))
    refine ⟨A, fun l => ?_⟩
    obtain ⟨C, hC⟩ := hA []
    obtain ⟨M, hM⟩ := (hs l).1.bounded_above_of_compact_support (hasCompactSupport_derl Pt_cont hP0 hc l)
    refine ⟨M * (C * Z.μ.real ((tsupport fun y : RamanujanSelberg.G k r => β y⁻¹)⁻¹)), fun a ha b hb g hg => ?_⟩
    rw [der_eq, hR, derl_cv_eq_cv_derl he Pt_cont Pt_add hs hc l]
    have hsub : (tsupport (iteratedFlowDeriv Pt l fun y : RamanujanSelberg.G k r => β y⁻¹))⁻¹ ⊆ (tsupport fun y : RamanujanSelberg.G k r => β y⁻¹)⁻¹ :=
      Set.inv_subset_inv.2 (tsupport_derl_subset Pt_cont hP0 _ l)
    have hi : IntegrableOn (fun h => φ (a * g * b * h)) ((tsupport fun y : RamanujanSelberg.G k r => β y⁻¹)⁻¹) Z.μ :=
      (hφc.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_compact hT
    refine (norm_convolution_le_mul_setIntegral Z φ _ hM hsub hTm _ hi).trans ?_
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
    have hb2 : ∫ h in (tsupport fun y : RamanujanSelberg.G k r => β y⁻¹)⁻¹, ‖φ (a * g * b * h)‖ ∂Z.μ ≤
        C * htI g ^ A * Z.μ.real ((tsupport fun y : RamanujanSelberg.G k r => β y⁻¹)⁻¹) := by
      have h2 := norm_setIntegral_le_of_norm_le_const (μ := Z.μ) (C := C * htI g ^ A)
        (f := fun h => ‖φ (a * g * b * h)‖) hT.measure_lt_top (fun h hh => by
          rw [norm_norm, mul_assoc (a * g) b h]
          exact hC a (Or.inl ha) (b * h) (Or.inr (Set.mul_mem_mul hb hh)) g hg)
      rwa [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h2
    calc M * ∫ h in (tsupport fun y : RamanujanSelberg.G k r => β y⁻¹)⁻¹, ‖φ (a * g * b * h)‖ ∂Z.μ
        ≤ M * (C * htI g ^ A * Z.μ.real ((tsupport fun y : RamanujanSelberg.G k r => β y⁻¹)⁻¹)) :=
          mul_le_mul_of_nonneg_left hb2 hM0
      _ = _ := by ring

end ArtinGaloisProofs.SmoothingPreservesGood

theorem ArtinGalois.AutomorphicHeckeAnalysis.Mo.goodUnderConvolutionOfUnimodular_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mo.GoodUnderConvolutionOfUnimodular := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Mo.GoodUnderConvolutionOfUnimodular
  intro _ _ k _ _ _ r Z hr Sg x φ β hφ hX hβ
  exact ArtinGaloisProofs.SmoothingPreservesGood.good_smoothing Z Sg φ β hφ hβ
