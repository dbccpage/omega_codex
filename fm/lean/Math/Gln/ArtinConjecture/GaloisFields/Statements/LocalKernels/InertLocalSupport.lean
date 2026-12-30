import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.LocalFormalSeries
set_option autoImplicit false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

def InertSliceVanishesLargeDet : Prop :=
  ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ∀ (G : Glob F k) (Q : QL G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → 2 * (r' + 1) < m + 1 →
  ∃ t₀ : ℤ, ∀ t : ℤ, t₀ < t → ∀ a : Q.x.G (r' + 1), ‖a.val.det‖ = (Q.x.q : ℝ) ^ t → Q.InertSliceIntegral (m + 1) (r' + 1) Φ a = 0

def MirabolicInvarianceInert : Prop :=
  ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ∀ (G : Glob F k) (Q : QL G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → 2 * (r' + 1) < m + 1 →
  ∃ V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K), V ∈ 𝓝 1 ∧ IsCompact V ∧ (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) ∧
    ∀ a p : Q.x.G (r' + 1), p.val ∈ V → (∀ j, p.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
      Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a * p) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a

def HSuppI : Prop :=
  ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ∀ (G : Glob F k) (Q : QL G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → 2 * (r' + 1) < m + 1 →
  ∀ t : ℤ, HasCompactSupport (fun a : Q.x.G (r' + 1) =>
    if ‖a.val.det‖ = (Q.x.q : ℝ) ^ t then Q.InertSliceIntegral (m + 1) (r' + 1) Φ a else 0)

def InertSliceLocallyConstant : Prop :=
  ArtinGalois.BaseChangeLemmaOfInputs.ForAllNumberFieldExtensions fun F k _ _ _ _ _ => ∀ (G : Glob F k) (Q : QL G) (m r' : ℕ) (ω : Q.x.Kˣ →* ℂˣ)
  (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ → 2 * (r' + 1) < m + 1 →
  ∀ t : ℤ, IsLocallyConstant (fun a : Q.x.G (r' + 1) =>
    if ‖a.val.det‖ = (Q.x.q : ℝ) ^ t then Q.InertSliceIntegral (m + 1) (r' + 1) Φ a else 0)

def InertLocalOrbitalOfPieces : Prop := InertSliceVanishesLargeDet → MirabolicInvarianceInert → HSuppI → InertSliceLocallyConstant → ArtinGalois.AutomorphicHeckeAnalysis.LocalOrbitalFormalSeries.HLocI2
end ArtinGalois.AutomorphicHeckeAnalysis.InertLocalOrbitalPieces
