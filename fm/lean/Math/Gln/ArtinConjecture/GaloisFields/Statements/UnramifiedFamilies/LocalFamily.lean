import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.WhittakerFamily
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section defs2
variable {k : Type} [Field k] [NumberField k]

def IsDiagonalNormalizingAddChar (w : RamanujanSelberg.Pl k) {N : ℕ} (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (t : GL (Fin N) (LocalCorrespondence.lf w).K) : Prop :=
  t.val.IsDiag ∧ ∀ a b : Fin N, b.val = a.val + 1 →
    (∀ y : (LocalCorrespondence.lf w).K, ‖y‖ ≤ 1 → ψ (t.val a a * (t.val b b)⁻¹ * y) = 1) ∧
    ∃ y : (LocalCorrespondence.lf w).K, ‖y‖ ≤ (LocalCorrespondence.lf w).q ∧ ψ (t.val a a * (t.val b b)⁻¹ * y) ≠ 1

def IsTranslatedSphericalWhittaker (w : RamanujanSelberg.Pl k) {N : ℕ} (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (t : GL (Fin N) (LocalCorrespondence.lf w).K) (e : Fin N → ℂ)
    (W : (LocalCorrespondence.lf w).G N → ℂ) : Prop :=
  (∀ u g : (LocalCorrespondence.lf w).G N, u.val.BlockTriangular id → (∀ i, u.val i i = 1) →
    W (u * g) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * W g) ∧
  (∀ g h : (LocalCorrespondence.lf w).G N, h ∈ RamanujanSelberg.KO w N → W (g * (t * h * t⁻¹)) = W g) ∧
  (∀ g y : (LocalCorrespondence.lf w).G N, hkLoc w g (fun x => W (x * t⁻¹)) y = sphericalHeckeEigenvalue₂ w e g * W (y * t⁻¹))

def IsSphericalHeckeEigenvector₃ (w : RamanujanSelberg.Pl k) {N : ℕ} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (e : Fin N → ℂ) (v : σ.V) : Prop :=
  v ≠ 0 ∧ (∀ h : (LocalCorrespondence.lf w).G N, h ∈ RamanujanSelberg.KO w N → σ.π h v = v) ∧
  ∀ (Λ : σ.V →ₗ[ℂ] ℂ) (g y : (LocalCorrespondence.lf w).G N),
    hkLoc w g (fun x => Λ (σ.π x v)) y = sphericalHeckeEigenvalue₂ w e g * Λ (σ.π y v)
end defs2

def UnrFamSt : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ), 0 < N →
  ∀ t : GL (Fin N) (LocalCorrespondence.lf w).K, IsDiagonalNormalizingAddChar w D.ψ t →
  ∀ (Ω : Type) [MeasurableSpace Ω] (e : Ω → Fin N → ℂ), Measurable e → (∀ o i, ‖e o i‖ = 1) →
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

def WhittakerFamilyOfLocalFamily : Prop := UnrFamSt → UnramifiedWhittakerFamily

def URepSt : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (N : ℕ), 0 < N →
  ∀ e : Fin N → ℂ, (∀ i, ‖e i‖ = 1) → ∃ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N,
    IsUnramifiedWithPowerSums σ (fun m => ∑ i, e i ^ m) ∧
    (∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r → (r (LocalCorrespondence.lf w) N σ).IsTemperedParameter) ∧
    σ.Generic ∧ ∃ v, IsSphericalHeckeEigenvector₃ w σ e v

def ShintaniCasselmanShalikaFormula : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ), 0 < N →
  ∀ (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (t : GL (Fin N) (LocalCorrespondence.lf w).K), IsDiagonalNormalizingAddChar w ψ t →
  ∀ (e : Fin N → ℂ) (W : (LocalCorrespondence.lf w).G N → ℂ), (∀ i, e i ≠ 0) → IsTranslatedSphericalWhittaker w ψ t e W →
    (∀ μ : Fin N → ℤ, W (cocharacterDiagonal D μ) = W 1 * casselmanShalikaValue₂ w μ e) ∧ (W 1 = 0 → ∀ g, W g = 0)

def UMeasSt : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ), 0 < N →
  ∀ (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (t : GL (Fin N) (LocalCorrespondence.lf w).K), IsDiagonalNormalizingAddChar w ψ t →
  ∀ (Ω : Type) [MeasurableSpace Ω] (e : Ω → Fin N → ℂ), Measurable e →
  ∀ W : Ω → (LocalCorrespondence.lf w).G N → ℂ, (∀ o, IsTranslatedSphericalWhittaker w ψ t (e o) (W o) ∧ ∀ μ : Fin N → ℤ, W o (cocharacterDiagonal D μ) = casselmanShalikaValue₂ w μ (e o)) →
  ∀ g, Measurable fun o => W o g

def UGamSt : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (N : ℕ), 0 < N →
  ∀ (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (t : GL (Fin N) (LocalCorrespondence.lf w).K), Continuous ψ → IsDiagonalNormalizingAddChar w ψ t →
  ∀ (Ω : Type) [MeasurableSpace Ω] (e : Ω → Fin N → ℂ), Measurable e → (∀ o i, ‖e o i‖ = 1) →
  ∀ (τ : Ω → LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (W : Ω → (LocalCorrespondence.lf w).G N → ℂ),
    (∀ o, W o ∈ (τ o).Wh ψ ∧ W o 1 = 1 ∧ IsTranslatedSphericalWhittaker w ψ t (e o) (W o)) →
  ∀ (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (r : ℕ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) (s : ℂ), Measurable fun o => rankinSelbergGamma D (τ o) σ s

def UDualSt : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (N : ℕ), 0 < N →
  ∀ e : Fin N → ℂ, (∀ i, ‖e i‖ = 1) → ∀ (σ₁ σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (v₁ : σ₁.V) (v₂ : σ₂.V),
    IsSphericalHeckeEigenvector₃ w σ₁ e v₁ → IsSphericalHeckeEigenvector₃ w σ₂ (fun i => (starRingEnd ℂ) (e i)) v₂ → σ₁.IsDual σ₂

def UGaugeSt : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ), 0 < N →
  ∀ (ψ : AddChar (LocalCorrespondence.lf w).K Circle) (t : GL (Fin N) (LocalCorrespondence.lf w).K), IsDiagonalNormalizingAddChar w ψ t →
  ∀ (Ω : Type) (e : Ω → Fin N → ℂ), (∀ o i, ‖e o i‖ = 1) →
  ∀ W : Ω → (LocalCorrespondence.lf w).G N → ℂ, (∀ o, IsTranslatedSphericalWhittaker w ψ t (e o) (W o) ∧ ∀ μ : Fin N → ℤ, W o (cocharacterDiagonal D μ) = casselmanShalikaValue₂ w μ (e o)) →
  GaugeW D W

def UnrFamOf : Prop := URepSt → ShintaniCasselmanShalikaFormula → UMeasSt → UGamSt → UDualSt → UGaugeSt → UnrFamSt

end ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace
