import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SliceLocalFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalSliceBound

def LinkS2 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v)
  (r' : ℕ) (e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K), Continuous e → Continuous e.symm →
  (∀ y, ‖e y‖ = ‖y‖) → (∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) →
  ∃ (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) (c₀ : ℂ), μ.IsHaarMeasure ∧ μ.IsMulRightInvariant ∧ c₀ ≠ 0 ∧
    ∀ (N : ℕ) (Φ : Matrix (Fin N) (Fin N) (g.Qs v h).x.K → ℂ) (M : ℝ),
      (∀ t : ℤ, IsLocallyConstant (fun a : (g.Qs v h).x.G (r' + 1) × (g.Qs v h).x.G (r' + 1) =>
          if ‖a.1.val.det‖ * ‖a.2.val.det‖ = ((g.Qs v h).x.q : ℝ) ^ t then (g.Qs v h).SplitSliceIntegral N (r' + 1) Φ a.1 a.2 else 0) ∧
        HasCompactSupport (fun a : (g.Qs v h).x.G (r' + 1) × (g.Qs v h).x.G (r' + 1) =>
          if ‖a.1.val.det‖ * ‖a.2.val.det‖ = ((g.Qs v h).x.q : ℝ) ^ t then (g.Qs v h).SplitSliceIntegral N (r' + 1) Φ a.1 a.2 else 0)) →
      ∀ (j : ℤ) (W : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ), IsLocallyConstant W →
        ∫ y, splitLocalSliceFactor g v h e Φ M j y * W y ∂μ =
          c₀ * ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces.sliceK (g.Qs v h) N (r' + 1) Φ (-j) (fun a₁ a₂ => W (splitPlacePoint g v h e a₁ a₂)) M

def LinkI2 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (v : (places k).V) (h : ¬ (places k).split v)
  (r' : ℕ), ∃ (μ : Measure (GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1))) (c₀ : ℂ), μ.IsHaarMeasure ∧ μ.IsMulRightInvariant ∧ c₀ ≠ 0 ∧
    ∀ (N : ℕ) (Φ : Matrix (Fin N) (Fin N) (g.Qi v h).x.K → ℂ) (M : ℝ),
      (∀ t : ℤ, IsLocallyConstant (fun a : (g.Qi v h).x.G (r' + 1) =>
          if ‖a.val.det‖ = ((g.Qi v h).x.q : ℝ) ^ t then (g.Qi v h).InertSliceIntegral N (r' + 1) Φ a else 0) ∧
        HasCompactSupport (fun a : (g.Qi v h).x.G (r' + 1) =>
          if ‖a.val.det‖ = ((g.Qi v h).x.q : ℝ) ^ t then (g.Qi v h).InertSliceIntegral N (r' + 1) Φ a else 0)) →
      ∀ (j : ℤ) (W : GT (ArtinGalois.AutomorphicHeckeAnalysis.SliceRegularity.PlacesAbove₄ g v) (r' + 1) → ℂ), IsLocallyConstant W →
        ∫ y, localOrbitalSliceInert g v h Φ M j y * W y ∂μ =
          c₀ * (g.Qi v h).slice N (r' + 1) Φ (-j) (fun a => W (inertPlacePoint g v h a)) M
end ArtinGalois.AutomorphicHeckeAnalysis.SliceLocalFactorSeries
