import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitSpectralKernel.WhittakerKernel
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPairEmbedding
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound ArtinGaloisProofs.SplitLocalGlobalComparison ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup

theorem ae_step (uniformSliceProperty : SMa') (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (hr : 0 < r) (Z : Fix k r)
    (S₀ T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ) (hhyp : ∀ j, ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.SobolevTestHypotheses Z j S₀ T h₀)
    (ν₀ : Measure (Dat k)) [IsFiniteMeasure ν₀] (K : Dat k → (GT T r → ℂ) →ₗ[ℂ] ℂ)
    (hInt : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.IsSpectralMeasureDensity Z S₀ T h₀ ν₀ K) (f₁ f₂ : GT T r → ℂ)
    (hf₁ : IsLocallyConstant f₁) (hs₁ : HasCompactSupport f₁) (hf₂ : IsLocallyConstant f₂) (hs₂ : HasCompactSupport f₂)
    (hspec : ∀ ν d ν' d', Z.IsWhittakerSpectralMeasure S₀ (Z.P fun g => h₀ g * f₁ (prT T g)) ν d →
      Z.IsWhittakerSpectralMeasure S₀ (Z.P fun g => h₀ g * f₂ (prT T g)) ν' d' → ∀ F : Dat k → ℂ, IsBoundedMeasurable₃ F →
      ∫ x, F x * d' x ∂ν' = ∫ x, F x * d x ∂ν) :
    ∀ᵐ x ∂ν₀, K x f₁ = K x f₂ := by
  obtain ⟨j, C, hj⟩ := uniformSliceProperty k r Z hr
  obtain ⟨-, hUnr, -, -, hall, -⟩ := hhyp j
  have ex : ∀ f : GT T r → ℂ, IsLocallyConstant f → HasCompactSupport f →
      ∃ ν d, Z.IsWhittakerSpectralMeasure S₀ (Z.P fun g => h₀ g * f (prT T g)) ν d := fun f hf hs => by
    obtain ⟨L, B, hL, hB, hIn, hLev, hSob, -⟩ := hall f hf hs
    obtain ⟨⟨ν, d, hsm, -⟩, -⟩ := hj S₀ _ L B hUnr hIn hL hLev hB hSob
    exact ⟨ν, d, hsm⟩
  obtain ⟨ν, d, h1⟩ := ex f₁ hf₁ hs₁
  obtain ⟨ν', d', h2⟩ := ex f₂ hf₂ hs₂
  obtain ⟨i1, e1⟩ := hInt f₁ hf₁ hs₁ ν d h1
  obtain ⟨i2, e2⟩ := hInt f₂ hf₂ hs₂ ν' d' h2
  refine ae_eq_of_integral_boundedMeasurable_mul_eq ν₀ _ _ i1 i2 fun F hF => ?_
  rw [← e1 F hF, ← e2 F hF, hspec ν d ν' d' h1 h2 F hF]
end ArtinGaloisProofs.SplitPairEmbedding
