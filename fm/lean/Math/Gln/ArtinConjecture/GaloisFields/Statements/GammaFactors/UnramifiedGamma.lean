import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValues
set_option autoImplicit false
open NumberField MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.LocalMeanUniqueness ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityAndLimit ArtinGalois.AutomorphicHeckeAnalysis.LocalIdentityInputs ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

def GamUnr2 : Prop := ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr → ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (m : ℕ)
    (σ : LocalCorrespondence.Irr x m), σ.Generic → 0 < m → ∃ (c₀ : ℂ) (e f : ℤ), ∀ (N : ℕ) (τ : LocalCorrespondence.Irr x N) (ts : Multiset ℂ), m ≤ N →
    τ.Generic → ts.card = N → (∀ t ∈ ts, t ≠ 0) → (rr x N τ).IsTemperedParameter → IsUnramifiedWithPowerSums τ (psum ts) →
    (∀ s, rankinSelbergEpsilon D τ σ s = c₀ ^ N * ts.prod ^ e * (x.q : ℂ) ^ (((N : ℤ) * f : ℤ) * s)) ∧
    (∀ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 → ∀ Vd : LocalCorrespondence.WD x m, (rr x m σ).IsDual Vd →
      ∀ s, rankinSelbergGamma D τ σ s = rankinSelbergEpsilon D τ σ s * frobeniusDetProduct (rr x m σ) Φ ts s / dualFrobeniusDetProduct Vd Φ ts s) ∧
    ∀ τ' : LocalCorrespondence.Irr x N, τ.IsDual τ' → IsUnramifiedWithPowerSums τ' (psum (ts.map (·⁻¹)))
end ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedGammaFactor
