import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardLocalDatum
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.OrbL
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.L9
def LocalWhittakerValue₂ {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) (v : (places k).V) : ℂ :=
  if h : (places k).split v then (g.Qs v h).SplitWhittakerOfTestFunction (Φs v h) 1 1 else (g.Qi v h).InertWhittakerOfTestFunction (Φi v h) 1
def RankZeroOrbitalFactorisation : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → Unimod → ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces.Conv →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) x, HasStandardSupport S → EOk S x → ∃ K : ℂ, ∀ i μ (D : FiniteLocalData g n), IsSupportedOffS T Tw n gc μ → IsStandardLocalDatum S x.1 x.2 i μ D →
      g.H _ 0 (S.Φ i μ) ab 1 = K * ∏ᶠ v, LocalWhittakerValue₂ g n D.Φs D.Φi v
def J3 : Prop := RankZeroOrbitalFactorisation → StandardDatumLocalOrbitsOfConvergence
end ArtinGalois.AutomorphicHeckeAnalysis.OrbL
