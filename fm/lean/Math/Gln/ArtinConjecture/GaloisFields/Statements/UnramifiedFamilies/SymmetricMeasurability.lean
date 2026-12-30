import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.LocalFamily
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def SymMeas {Ω : Type} [MeasurableSpace Ω] {N : ℕ} (e : Ω → Fin N → ℂ) : Prop :=
  ∀ j : ℕ, Measurable fun o => (∏ i, (Polynomial.X - Polynomial.C (e o i))).coeff j

def UnrFamSt : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ), 0 < N →
  ∀ t : GL (Fin N) (LocalCorrespondence.lf w).K, IsDiagonalNormalizingAddChar w D.ψ t →
  ∀ (Ω : Type) [MeasurableSpace Ω] (e : Ω → Fin N → ℂ), SymMeas e → (∀ o i, ‖e o i‖ = 1) →
  ∃ (τ₁ τ₂ : Ω → LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (W₁ W₂ : Ω → (LocalCorrespondence.lf w).G N → ℂ),
    (∀ o, IsTranslatedSphericalWhittaker w D.ψ t (e o) (W₁ o) ∧ IsTranslatedSphericalWhittaker w D.ψ⁻¹ t (fun i => (starRingEnd ℂ) (e o i)) (W₂ o)) ∧
    (∀ o, W₁ o 1 = 1 ∧ W₂ o 1 = 1) ∧
    (∀ o (μ : Fin N → ℤ), W₁ o (cocharacterDiagonal D μ) = casselmanShalikaValue₂ w μ (e o) ∧
      W₂ o (cocharacterDiagonal D μ) = casselmanShalikaValue₂ w μ (fun i => (starRingEnd ℂ) (e o i))) ∧
    (∀ g₁ g₂, Measurable fun o => W₁ o g₁ * W₂ o g₂) ∧
    (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ o,
      (r (LocalCorrespondence.lf w) N (τ₁ o)).IsTemperedParameter ∧ (r (LocalCorrespondence.lf w) N (τ₂ o)).IsTemperedParameter) ∧
    (∀ o, W₁ o ∈ (τ₁ o).Wh D.ψ ∧ W₂ o ∈ (τ₂ o).Wh D.ψ⁻¹) ∧
    (∀ o, (τ₁ o).IsDual (τ₂ o)) ∧
    (∀ o, IsUnramifiedWithPowerSums (τ₁ o) fun m => ∑ i, e o i ^ m) ∧
    (∀ (D₁ D₂ : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (r : ℕ) (σ₁ σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) (s : ℂ),
      Measurable fun o => rankinSelbergGamma D₁ (τ₁ o) σ₁ s * rankinSelbergGamma D₂ (τ₂ o) σ₂ s) ∧
    GaugeW D W₁ ∧ GaugeW D W₂

def WhittakerFamilyOfSymmetricFamily : Prop := UnrFamSt → UnramifiedWhittakerFamily

def UMeasSt : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ), 0 < N →
  ∀ (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (t : GL (Fin N) (LocalCorrespondence.lf w).K), IsDiagonalNormalizingAddChar w ψ t →
  ∀ (Ω : Type) [MeasurableSpace Ω] (e : Ω → Fin N → ℂ), SymMeas e →
  ∀ W : Ω → (LocalCorrespondence.lf w).G N → ℂ, (∀ o, IsTranslatedSphericalWhittaker w ψ t (e o) (W o) ∧ ∀ μ : Fin N → ℤ, W o (cocharacterDiagonal D μ) = casselmanShalikaValue₂ w μ (e o)) →
  ∀ g, Measurable fun o => W o g

def UGamSt : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (N : ℕ), 0 < N →
  ∀ (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (t : GL (Fin N) (LocalCorrespondence.lf w).K), Continuous ψ → IsDiagonalNormalizingAddChar w ψ t →
  ∀ (Ω : Type) [MeasurableSpace Ω] (e : Ω → Fin N → ℂ), SymMeas e → (∀ o i, ‖e o i‖ = 1) →
  ∀ (τ : Ω → LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (W : Ω → (LocalCorrespondence.lf w).G N → ℂ),
    (∀ o, W o ∈ (τ o).Wh ψ ∧ W o 1 = 1 ∧ IsTranslatedSphericalWhittaker w ψ t (e o) (W o)) →
  ∀ (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (r : ℕ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) (s : ℂ), Measurable fun o => rankinSelbergGamma D (τ o) σ s

def UnrFamOf : Prop := URepSt → ShintaniCasselmanShalikaFormula → UMeasSt → UGamSt → UDualSt → UGaugeSt → UnrFamSt
end ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable
