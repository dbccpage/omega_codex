import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationAtPlace
set_option autoImplicit false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

def HLocS2 : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ∀ (G : Glob F k) (Q : QS G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → 2 * (r' + 1) < m + 1 →
  ∃ (t₀ : ℤ) (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)), V ∈ 𝓝 1 ∧ IsCompact V ∧
    (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) ∧
    (∀ t : ℤ, t₀ < t → ∀ a₁ a₂ : Q.x.G (r' + 1), ‖a₁.val.det‖ * ‖a₂.val.det‖ = (Q.x.q : ℝ) ^ t →
      Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂ = 0) ∧
    (∀ a₁ a₂ p₁ p₂ : Q.x.G (r' + 1), p₁.val ∈ V → p₂.val ∈ V →
      (∀ j, p₁.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
      (∀ j, p₂.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
      Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂) ∧
    ∀ t : ℤ, IsLocallyConstant (fun a : Q.x.G (r' + 1) × Q.x.G (r' + 1) =>
        if ‖a.1.val.det‖ * ‖a.2.val.det‖ = (Q.x.q : ℝ) ^ t then Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a.1 a.2 else 0) ∧
      HasCompactSupport (fun a : Q.x.G (r' + 1) × Q.x.G (r' + 1) =>
        if ‖a.1.val.det‖ * ‖a.2.val.det‖ = (Q.x.q : ℝ) ^ t then Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a.1 a.2 else 0)

def HLocI2 : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ∀ (G : Glob F k) (Q : QL G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → 2 * (r' + 1) < m + 1 →
  ∃ (t₀ : ℤ) (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K)), V ∈ 𝓝 1 ∧ IsCompact V ∧
    (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) ∧
    (∀ t : ℤ, t₀ < t → ∀ a : Q.x.G (r' + 1), ‖a.val.det‖ = (Q.x.q : ℝ) ^ t → Q.InertSliceIntegral (m + 1) (r' + 1) Φ a = 0) ∧
    (∀ a p : Q.x.G (r' + 1), p.val ∈ V → (∀ j, p.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
      Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a * p) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a) ∧
    ∀ t : ℤ, IsLocallyConstant (fun a : Q.x.G (r' + 1) =>
        if ‖a.val.det‖ = (Q.x.q : ℝ) ^ t then Q.InertSliceIntegral (m + 1) (r' + 1) Φ a else 0) ∧
      HasCompactSupport (fun a : Q.x.G (r' + 1) =>
        if ‖a.val.det‖ = (Q.x.q : ℝ) ^ t then Q.InertSliceIntegral (m + 1) (r' + 1) Φ a else 0)
end ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries
