import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.Defs
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def PhiOf {N : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) (v : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) : Prop :=
  ∀ g : Matrix (Fin N) (Fin N) ℂ, IsUnit g.det →
    Φ (g⁻¹ * g.map conj) = ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * g) ∂μ

def OrthogonalPeriodWellDefined : Prop := ∀ (N : ℕ) (l : Fin N → ℤ) (v : Matrix (Fin N) (Fin N) ℂ → ℂ), 0 < N → IsInPrincipalSeries l v →
  ContinuousOn v {g | IsUnit g.det} →
  ∀ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ → μ.IsMulRightInvariant → μ.IsMulLeftInvariant →
  ∀ (r : Matrix (Fin N) (Fin N) ℝ) (g : Matrix (Fin N) (Fin N) ℂ), IsUnit r.det → IsUnit g.det →
    ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * r.map (algebraMap ℝ ℂ) * g) ∂μ =
      ∫ o, v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * g) ∂μ
def PrincipalSeriesTestVectorExists : Prop := ∀ (N : ℕ) (l : Fin N → ℤ), 0 < N → StrictMono l →
  ∃ v : Matrix (Fin N) (Fin N) ℂ → ℂ, IsInPrincipalSeries l v ∧ IsUnitaryGroupFinite v ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} ∧
    ∀ g : Matrix (Fin N) (Fin N) ℂ, ‖g.det‖ = 1 → v g = ArtinGalois.KA.vec l g
def WhittakerTranslateNonvanishing : Prop := ∀ (N : ℕ) (l : Fin N → ℤ) (v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ), 0 < N → StrictMono l → IsInPrincipalSeries l v →
  IsUnitaryGroupFinite v → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} → (∀ g, ‖g.det‖ = 1 → v g = ArtinGalois.KA.vec l g) →
  ∀ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ → μ.IsMulRightInvariant → PhiOf μ v Φ →
  ∀ ψ : AddChar ℂ Circle, Continuous ψ → ψ ≠ 1 → (∀ x : ℝ, ψ (x : ℂ) = 1) →
    ∃ a : Matrix (Fin N) (Fin N) ℂ, IsUnit a.det ∧ WPhiInf ψ (fun s => Φ (a⁻¹ * s * a.map conj)) ≠ 0
def OrthogonalPeriodDerivativeDecay : Prop := ∀ (N : ℕ) (l : Fin N → ℤ) (κ : ℕ) (v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ), 0 < N → 1 ≤ κ →
  (∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i) → IsInPrincipalSeries l v → IsUnitaryGroupFinite v →
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} → (∀ g, ‖g.det‖ = 1 → v g = ArtinGalois.KA.vec l g) →
  ∀ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ → μ.IsMulRightInvariant → PhiOf μ v Φ →
    ∀ j : ℕ, ∃ C : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 →
      ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin N) (Fin N) ℂ => Φ ((1 + Y)⁻¹ * s * (1 + Y).map conj)) 0‖ ≤
        C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))

def ArchimedeanTestFunctionWeak : Prop := ∀ N : ℕ, 0 < N → ∃ κ₀ : ℕ, ∀ (l : Fin N → ℤ) (κ : ℕ), κ₀ ≤ κ → 1 ≤ κ →
  (∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i) →
  ∀ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ → μ.IsMulRightInvariant →
  ∀ ψ : AddChar ℂ Circle, Continuous ψ → ψ ≠ 1 → (∀ x : ℝ, ψ (x : ℂ) = 1) →
  ∃ (Φ v : Matrix (Fin N) (Fin N) ℂ → ℂ), IsInPrincipalSeries l v ∧
    (∃ (w : Matrix (Fin N) (Fin N) ℂ → ℂ) (b : Matrix (Fin N) (Fin N) ℂ), IsUnit b.det ∧ IsUnitaryGroupFinite w ∧ v = fun g => w (g * b)) ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} ∧ PhiOf μ v Φ ∧ WPhiInf ψ Φ = 1 ∧
    ∀ j : ℕ, ∃ C : ℝ, ∀ s : Matrix (Fin N) (Fin N) ℂ, s * s.map conj = 1 →
      ‖iteratedFDeriv ℝ j (fun Y : Matrix (Fin N) (Fin N) ℂ => Φ ((1 + Y)⁻¹ * s * (1 + Y).map conj)) 0‖ ≤
        C * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))

def L2a : Prop := OrthogonalPeriodWellDefined
def L2d : Prop := PrincipalSeriesTestVectorExists
def L2b : Prop := OrthogonalPeriodWellDefined → WhittakerTranslateNonvanishing
def L2c : Prop := ArtinGalois.KA.IncreasingWeightHaarBound → OrthogonalPeriodWellDefined → OrthogonalPeriodDerivativeDecay
def ArchimedeanTestFunctionAssembly : Prop := OrthogonalPeriodWellDefined → WhittakerTranslateNonvanishing → OrthogonalPeriodDerivativeDecay → PrincipalSeriesTestVectorExists → ArchimedeanTestFunctionWeak
end ArtinGalois.EllipticWhittakerLocal
