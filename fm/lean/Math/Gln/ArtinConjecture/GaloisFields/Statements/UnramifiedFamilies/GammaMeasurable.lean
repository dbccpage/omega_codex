import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.SymmetricMeasurability
import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValues
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.GammaFactorMeasurability
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace
  ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable

def GammaIndependentOfNotGeneric : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n m : ℕ) (τ τ' : LocalCorrespondence.Irr x n) (σ : LocalCorrespondence.Irr x m), ¬ σ.Generic →
  ∀ s : ℂ, rankinSelbergGamma D τ σ s = rankinSelbergGamma D τ' σ s

def UGamSt2 : Prop := LocalCorrespondence.LLC → ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.GamUnr → GammaIndependentOfNotGeneric →
  ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (N : ℕ), 0 < N →
  ∀ (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (t : GL (Fin N) (LocalCorrespondence.lf w).K), Continuous ψ → IsDiagonalNormalizingAddChar w ψ t →
  ∀ (Ω : Type) [MeasurableSpace Ω] (e : Ω → Fin N → ℂ), SymMeas e → (∀ o i, ‖e o i‖ = 1) →
  ∀ (τ : Ω → LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (W : Ω → (LocalCorrespondence.lf w).G N → ℂ),
    (∀ o, W o ∈ (τ o).Wh ψ ∧ W o 1 = 1 ∧ IsTranslatedSphericalWhittaker w ψ t (e o) (W o) ∧ IsUnramifiedWithPowerSums (τ o) (fun m => ∑ i, e o i ^ m) ∧
      ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → (r (LocalCorrespondence.lf w) N (τ o)).IsTemperedParameter) →
  ∀ (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (r : ℕ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) (s : ℂ), Measurable fun o => rankinSelbergGamma D (τ o) σ s
end ArtinGalois.AutomorphicHeckeAnalysis.GammaFactorMeasurability
