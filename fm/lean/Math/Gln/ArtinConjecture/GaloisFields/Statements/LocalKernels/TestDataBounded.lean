import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.TestDataLocalBounds
set_option autoImplicit false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.KsU
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces

def TestD3 : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n r' : ℕ) (v : (places k).V) (D D' : FiniteLocalData g n),
  2 * (r' + 1) < 2 * n + 1 → D.IsAdmissibleLocalData₂ → D'.IsAdmissibleLocalData₂ → (∀ h, ∃ B : ℝ, ∀ x, ‖D.Φs v h x‖ ≤ B) → (∀ h, ∃ B : ℝ, ∀ x, ‖D.Φi v h x‖ ≤ B) →
  (∀ h, ∃ B : ℝ, ∀ x, ‖D'.Φs v h x‖ ≤ B) → (∀ h, ∃ B : ℝ, ∀ x, ‖D'.Φi v h x‖ ≤ B) →
  (∀ h : (places k).split v, ∀ O : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qs v h).x.K), O ∈ 𝓝 1 →
    ∃ (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qs v h).x.K))
    (ω ω' : (g.Qs v h).x.Kˣ →* ℂˣ) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (D.Φs v h)) (E' : SplitWhittakerFamily (g.Qs v h) (2 * n) (D'.Φs v h)),
    V ⊆ O ∧ V ∈ 𝓝 1 ∧ IsCompact V ∧ (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) ∧
    IsMirabolicInvariantSplit (g.Qs v h) (2 * n) r' V (D.Φs v h) ∧ IsMirabolicInvariantSplit (g.Qs v h) (2 * n) r' V (D'.Φs v h) ∧
    (g.Qs v h).Test ω (D.Φs v h) ∧ IsUniformSplitFamily E ∧ SplitLevelCompatible (g.Qs v h) (2 * n) r' V (D.Φs v h) E ∧ IsUnitaryCharacter₂ ω ∧
    (g.Qs v h).Test ω' (D'.Φs v h) ∧ IsUniformSplitFamily E' ∧ SplitLevelCompatible (g.Qs v h) (2 * n) r' V (D'.Φs v h) E' ∧ IsUnitaryCharacter₂ ω') ∧
  (∀ h : ¬ (places k).split v, ∀ O : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K), O ∈ 𝓝 1 →
    ∃ (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) (g.Qi v h).x.K))
    (ω ω' : (g.Qi v h).x.Kˣ →* ℂˣ) (E : ArtinGalois.EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D.Φi v h))
    (E' : ArtinGalois.EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (D'.Φi v h)),
    V ⊆ O ∧ V ∈ 𝓝 1 ∧ IsCompact V ∧ (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) ∧
    IsMirabolicInvariantInert (g.Qi v h) (2 * n) r' V (D.Φi v h) ∧ IsMirabolicInvariantInert (g.Qi v h) (2 * n) r' V (D'.Φi v h) ∧
    (g.Qi v h).Test ω (D.Φi v h) ∧ IsUniformInertFamily E ∧ InertLevelCompatible (g.Qi v h) (2 * n) r' V (D.Φi v h) E ∧ IsUnitaryCharacter₂ ω ∧
    (g.Qi v h).Test ω' (D'.Φi v h) ∧ IsUniformInertFamily E' ∧ InertLevelCompatible (g.Qi v h) (2 * n) r' V (D'.Φi v h) E' ∧ IsUnitaryCharacter₂ ω')
end ArtinGalois.AutomorphicHeckeAnalysis.KsU
