import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FunctionalCalculus.SphericalInvarianceKey
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part28
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Filter Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ClosedSpanOperatorsKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.HeckeSpectralCalculusStatements

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem closedSpan_sphericalL2Set_eq (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) : ClosedSpan₂ (SphericalL2Set Z Sg) = ArtinGalois.AutomorphicHeckeAnalysis.Kx.SphericalClosedSpan Z Sg := by
  unfold ClosedSpan₂ ArtinGalois.AutomorphicHeckeAnalysis.Kx.SphericalClosedSpan SphericalL2Set
  congr 2
  ext f
  constructor <;> rintro ⟨u, hu, e⟩ <;> exact ⟨u, hu, e.symm⟩

theorem heckeFunctionsDense_of_opsP (hO : HeckeOperatorsCommuteProjection) : HeckeFunctionsDense := by
  intro hS hSat hSp hK hA hU k _ _ _ r Z hr Sg u hu ν d hsp G hG ε hε
  obtain ⟨ι, hι, T, π, Rop, hπ, hT, hR, hR4, hL, hP⟩ := hO hS hSat hSp hK hA k r Z hr Sg
  obtain ⟨Φ, μ, hΦ⟩ := hS (FundamentalDomainL2 Z) ι T hT
  have hΦ' : SpecOut T Φ μ := hΦ
  have hBM : ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G → IsBoundedMeasurable₃ (G ∘ π) := fun G hG =>
    ⟨hG.1.comp hπ, hG.2.elim fun B hB => ⟨B, fun x => hB _⟩⟩
  have hx0 : hu.2.2.2.toLp u ∈ ClosedSpan₂ (SphericalL2Set Z Sg) := subset_K _ ⟨u, hu, rfl⟩
  refine ⟨G, hG, ?_, Φ (G ∘ π) (hu.2.2.2.toLp u), ?_, fun u' hu' ν' d' h' => hL Φ μ hΦ' u u' ν' d' G hu hu' h' hG, ?_⟩
  · simp only [sub_self, mul_zero, zero_mul, integral_zero, norm_zero]
    exact hε.le
  · rw [← closedSpan_sphericalL2Set_eq]
    have hc := (hΦ'.2.2 _ (hBM G hG)).2.2.2.2.2 _ hP
    have e : (ClosedSpan₂ (SphericalL2Set Z Sg)).starProjection (Φ (G ∘ π) (hu.2.2.2.toLp u)) = Φ (G ∘ π) (hu.2.2.2.toLp u) := by
      rw [← ContinuousLinearMap.mul_apply, hc.eq, ContinuousLinearMap.mul_apply, proj_self _ _ hx0]
    rw [← e]
    exact Submodule.starProjection_apply_mem _ _
  · have hGs : IsBoundedMeasurable₃ (star G * G) := boundedMeasurable_mul_data (boundedMeasurable_star_data hG) hG
    have h1 := hL Φ μ hΦ' u u ν d (star G * G) hu hu hsp hGs
    have h2 : Φ ((star G * G) ∘ π) = star (Φ (G ∘ π)) * Φ (G ∘ π) := by
      rw [← (hΦ'.2.2 _ (hBM G hG)).2.1]
      exact ((hΦ'.2.2 _ (hBM (star G) (boundedMeasurable_star_data hG))).2.2.2.1 _ (hBM G hG)).1
    rw [h2, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at h1
    rw [Complex.ofReal_pow]
    exact h1

theorem xInv_of_link (hL : Link) : ArtinGalois.ConditionalImplications.SphericalClosureInvarianceClaim :=
  calculusPreservesSphericalClosure_of (heckeFunctionsDense_of_opsP (heckeOperatorsCommuteProjection_of (fn_of heckeBoundedOnSphericalL2_holds fnAdj fnR smoothingCommutesHecke_holds) hL))

theorem xCalc2_of_link (hL : Link) : ArtinGalois.ConditionalImplications.XCalc2 := xCalc_of_link hL

end ArtinGaloisProofs.ClosedSpanOperatorsKey
