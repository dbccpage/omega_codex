import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.DensityUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.DualFixedVectorsPairing
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

section glob
variable {k : Fld} [NumberField k] [IsCMField k]
variable (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {r : ℕ}
  (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K) (he : Continuous e) (hes : Continuous e.symm)

theorem splitEmbed_comm (p q : (g.Qs v h).x.G r) :
    splitPlacePoint g v h e 1 q * splitPlacePoint g v h e p 1 = splitPlacePoint g v h e p 1 * splitPlacePoint g v h e 1 q := by
  rw [← splitEmbed_mul, ← splitEmbed_mul]; simp

include he hes in
theorem fstAverage_locallyConstant_compactSupport (μ0 : Measure ((g.Qs v h).x.G r)) (ψ0 : (g.Qs v h).x.G r → ℂ) (P0 : Subgroup ((g.Qs v h).x.G r))
    (hc : IsCompact (P0 : Set ((g.Qs v h).x.G r))) (hnull : μ0 (P0 : Set _)ᶜ = 0)
    (f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) (hf : IsLocallyConstant f) (hs : HasCompactSupport f) :
    IsLocallyConstant (av1 g v h e μ0 ψ0 f) ∧ HasCompactSupport (av1 g v h e μ0 ψ0 f) := by
  obtain ⟨V, hV, hVf⟩ := lc_left hf hs
  refine ⟨lc_of_left hV fun n hn y => ?_, ?_⟩
  · unfold av1; congr 1; funext p; rw [mul_assoc, hVf n hn]
  · unfold av1
    have hfc : Continuous (fun p : (g.Qs v h).x.G r => (splitPlacePoint g v h e p 1)⁻¹) :=
      ((continuous_splitEmbed g v h e he hes).comp (continuous_id.prodMk continuous_const)).inv
    have := ArtinGaloisProofs.LocalAveragingAdjoint.hasCompactSupport_Ts μ0 (P0 : Set _) hc hnull _ hfc (fun p => (ψ0 p)⁻¹) f hs
    unfold ArtinGaloisProofs.LocalAveragingAdjoint.AdjointAveragingOperator at this
    simp only [inv_inv] at this
    exact this

include he hes in
theorem sndAverage_locallyConstant_compactSupport (μ0 : Measure ((g.Qs v h).x.G r)) (ψ0 : (g.Qs v h).x.G r → ℂ) (P0 : Subgroup ((g.Qs v h).x.G r))
    (hc : IsCompact (P0 : Set ((g.Qs v h).x.G r))) (hnull : μ0 (P0 : Set _)ᶜ = 0)
    (f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) (hf : IsLocallyConstant f) (hs : HasCompactSupport f) :
    IsLocallyConstant (av2 g v h e μ0 ψ0 f) ∧ HasCompactSupport (av2 g v h e μ0 ψ0 f) := by
  obtain ⟨V, hV, hVf⟩ := lc_left hf hs
  refine ⟨lc_of_left hV fun n hn y => ?_, ?_⟩
  · unfold av2; congr 1; funext p; rw [mul_assoc, hVf n hn]
  · unfold av2
    have hfc : Continuous (fun p : (g.Qs v h).x.G r => (splitPlacePoint g v h e 1 p)⁻¹) :=
      ((continuous_splitEmbed g v h e he hes).comp (continuous_const.prodMk continuous_id)).inv
    have := ArtinGaloisProofs.LocalAveragingAdjoint.hasCompactSupport_Ts μ0 (P0 : Set _) hc hnull _ hfc ψ0 f hs
    unfold ArtinGaloisProofs.LocalAveragingAdjoint.AdjointAveragingOperator at this
    simp only [inv_inv] at this
    exact this

theorem fstAverage_invariant_snd (μ0 : Measure ((g.Qs v h).x.G r)) (ψ0 : (g.Qs v h).x.G r → ℂ)
    (f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ) (m : (g.Qs v h).x.G r)
    (hm : ∀ y, f (y * splitPlacePoint g v h e 1 m) = f y) (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) :
    av1 g v h e μ0 ψ0 f (y * splitPlacePoint g v h e 1 m) = av1 g v h e μ0 ψ0 f y := by
  unfold av1; congr 1; funext p
  rw [mul_assoc, splitEmbed_comm, ← mul_assoc, hm]

theorem inv_single (P0 : Subgroup ((g.Qs v h).x.G r)) (V₀ : Set (Matrix (Fin r) (Fin r) (g.Qs v h).x.K))
    (f : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r → ℂ)
    (hinv : ∀ y (κ₁ κ₂ : (g.Qs v h).x.G r), κ₁ ∈ P0 → κ₂ ∈ P0 → κ₁.val ∈ V₀ → κ₂.val ∈ V₀ →
      f (y * splitPlacePoint g v h e κ₁ κ₂) = f y)
    (c : (g.Qs v h).x.G r) (hcP : c ∈ P0) (hcV : c.val ∈ V₀) (κ : (g.Qs v h).x.G r) (hκ : κ.val ∈ QuotientNeighbourhood P0 V₀)
    (y : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) r) :
    f (y * splitPlacePoint g v h e κ 1) = f y ∧ f (y * splitPlacePoint g v h e 1 κ) = f y := by
  obtain ⟨a, b, haP, hbP, haV, hbV, hκe⟩ := hκ
  have hκ' : κ = a⁻¹ * b := Units.ext hκe
  subst hκ'
  constructor
  · have h1 := hinv (y * splitPlacePoint g v h e a⁻¹ c⁻¹) a c haP hcP haV hcV
    have h2 := hinv (y * splitPlacePoint g v h e a⁻¹ c⁻¹) b c hbP hcP hbV hcV
    rw [mul_assoc, ← splitEmbed_mul] at h1 h2
    simp only [inv_mul_cancel, splitEmbed_one, mul_one] at h1 h2
    rw [h2, h1]
  · have h1 := hinv (y * splitPlacePoint g v h e c⁻¹ a⁻¹) c a hcP haP hcV haV
    have h2 := hinv (y * splitPlacePoint g v h e c⁻¹ a⁻¹) c b hcP hbP hcV hbV
    rw [mul_assoc, ← splitEmbed_mul] at h1 h2
    simp only [inv_mul_cancel, splitEmbed_one, mul_one] at h1 h2
    rw [h2, h1]
end glob
end ArtinGaloisProofs.SplitPairEmbedding
