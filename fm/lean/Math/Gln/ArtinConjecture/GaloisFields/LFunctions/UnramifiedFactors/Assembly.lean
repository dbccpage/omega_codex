import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.EulerFactorization
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation

theorem core_alg {ι : Type} (s : Finset ι) (asS asC : ℂ) (resS res : ℝ) (wt la a : ι → ℂ) (lr ρ : ι → ℝ)
    (hA : asC = asS * ∏ v ∈ s, la v) (hR : res = resS * ∏ v ∈ s, lr v)
    (hW : ∀ v ∈ s, wt v * (lr v : ℂ) = a v * ρ v * la v) :
    asS * (∏ v ∈ s, wt v) * ((res : ℝ) : ℂ) = (∏ v ∈ s, a v) * ((∏ v ∈ s, ρ v : ℝ) : ℂ) * asC * (resS : ℂ) := by
  have h1 : (∏ v ∈ s, wt v) * ((∏ v ∈ s, lr v : ℝ) : ℂ) = ∏ v ∈ s, (a v * ρ v * la v) := by
    push_cast
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hW
  rw [hR, hA]
  push_cast at h1 ⊢
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at h1
  calc asS * (∏ v ∈ s, wt v) * (↑resS * ∏ v ∈ s, (lr v : ℂ))
      = asS * ↑resS * ((∏ v ∈ s, wt v) * ∏ v ∈ s, (lr v : ℂ)) := by ring
    _ = _ := by rw [h1]; ring

theorem prod_bd {ι : Type} (s : Finset ι) (C : ℝ) (hC : 0 < C) (ρ : ι → ℝ) (h : ∀ v ∈ s, C⁻¹ ≤ ρ v ∧ ρ v ≤ C) :
    (max C 1 ^ s.card)⁻¹ ≤ ∏ v ∈ s, ρ v ∧ ∏ v ∈ s, ρ v ≤ max C 1 ^ s.card := by
  have hM : 1 ≤ max C 1 := le_max_right _ _
  have hM0 : 0 < max C 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [← inv_pow, ← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro v _; positivity
    · intro v hv
      exact le_trans (inv_anti₀ hC (le_max_left _ _)) (h v hv).1
  · rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro v hv
      exact le_trans (inv_pos.mpr hC).le (h v hv).1
    · intro v hv
      exact le_trans (h v hv).2 (le_max_left _ _)

end ArtinGaloisProofs.MeanTestUnramified

namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

theorem unramifiedFactors_holds : ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.UnramifiedComputationOfFactors := by
  intro hP hA hR hW hH
  have hP' := hP hH
  have hA' := hA hH
  have hR' := hR hH
  have hW' := hW hH
  unfold ForallGlobalChoices ForallTwistData at *
  intro k i1 i2 k' L K i3 i4 hS T gc hB g n O hn
  obtain ⟨a1, h1⟩ := hP' k k' L K hS T gc hB g n O hn
  obtain ⟨a2, h2⟩ := hA' k k' L K hS T gc hB g n O hn
  obtain ⟨a3, h3⟩ := hR' k k' L K hS T gc hB g n O hn
  obtain ⟨a4, h4⟩ := hW' k k' L K hS T gc hB g n O hn
  refine ⟨max (max a1 a2) (max a3 a4), ?_⟩
  intro κ hκ Tw hN S hSW
  obtain ⟨a, C, hC, hw⟩ := h4 κ (by omega) Tw hN S hSW
  refine ⟨∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S, a v, max C 1 ^ (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S).card, by positivity, ?_⟩
  intro i τ π hm
  have hw' := hw i τ π hm
  choose! ρ hρ using hw'
  have hb := ArtinGaloisProofs.MeanTestUnramified.prod_bd _ C hC ρ (fun v hv => ⟨(hρ v hv).1, (hρ v hv).2.1⟩)
  refine ⟨∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S \ (W0 T Tw n gc).S, ρ v, hb.1, hb.2, h1 κ (by omega) Tw hN S hSW i τ π hm, ?_⟩
  exact ArtinGaloisProofs.MeanTestUnramified.core_alg _ _ _ _ _ _ _ _ _ ρ (h2 κ (by omega) Tw hN S hSW i τ π hm)
    (h3 κ (by omega) Tw hN S hSW i τ π hm) (fun v hv => (hρ v hv).2.2)

theorem kirillovWitnessesOfWeylFormula_of : ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.KirillovWitnessImplication → ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.RankinSelbergResiduePos → ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.AsFac → ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.RankinSelbergFactorisation → ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.WtU → ArtinGalois.AutomorphicHeckeAnalysis.Mz.NormalisedWitnessesOfWeylFormula := fun hw hp ha hr hu h1 h2 _ _ =>
  ⟨hw h1 h2, unramifiedFactors_holds hp ha hr hu⟩
end ArtinGaloisProofs.MeanTestUnramified
