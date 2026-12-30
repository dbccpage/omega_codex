import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.DerivativesDecay
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

instance instMeasUnitary (N : ℕ) : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) := borel _

def unitaryGroupAverage {N : ℕ} (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) (α : Matrix.unitaryGroup (Fin N) ℂ → ℂ)
    (v : Matrix (Fin N) (Fin N) ℂ → ℂ) : Matrix (Fin N) (Fin N) ℂ → ℂ :=
  fun g => ∫ k, v (g * (k : Matrix (Fin N) (Fin N) ℂ)) * α k ∂ν

def PhiAvg {N : ℕ} (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) (α : Matrix.unitaryGroup (Fin N) ℂ → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ → ℂ) : Matrix (Fin N) (Fin N) ℂ → ℂ :=
  fun s => ∫ k, Φ ((k : Matrix (Fin N) (Fin N) ℂ)⁻¹ * s * (k : Matrix (Fin N) (Fin N) ℂ).map conj) * α k ∂ν

def IsUnitaryEntryPolynomial {N : ℕ} (α : Matrix.unitaryGroup (Fin N) ℂ → ℂ) : Prop :=
  α ∈ Algebra.adjoin ℂ (Set.range (fun p : Fin N × Fin N => fun k : Matrix.unitaryGroup (Fin N) ℂ =>
      (k : Matrix (Fin N) (Fin N) ℂ) p.1 p.2) ∪
    Set.range (fun p : Fin N × Fin N => fun k : Matrix.unitaryGroup (Fin N) ℂ =>
      conj ((k : Matrix (Fin N) (Fin N) ℂ) p.1 p.2)))

def HaarUSt : Prop := ∀ N : ℕ, 0 < N → ∃ ν : Measure (Matrix.unitaryGroup (Fin N) ℂ),
  IsProbabilityMeasure ν ∧ ν.IsMulLeftInvariant ∧ ν.IsMulRightInvariant

def UnitaryAverageKFinite : Prop := ∀ (N : ℕ) (l : Fin N → ℤ) (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ))
  (α : Matrix.unitaryGroup (Fin N) ℂ → ℂ) (v : Matrix (Fin N) (Fin N) ℂ → ℂ), 0 < N →
  IsProbabilityMeasure ν → ν.IsMulLeftInvariant → ν.IsMulRightInvariant → IsUnitaryEntryPolynomial α → IsInPrincipalSeries l v →
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} →
  IsInPrincipalSeries l (unitaryGroupAverage ν α v) ∧ IsUnitaryGroupFinite (unitaryGroupAverage ν α v) ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (unitaryGroupAverage ν α v) {g | IsUnit g.det}

def UnitaryAveragePeriodFubini : Prop := ∀ (N : ℕ) (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ))
  (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) (α : Matrix.unitaryGroup (Fin N) ℂ → ℂ)
  (v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ), 0 < N → IsProbabilityMeasure μ → IsProbabilityMeasure ν → Continuous α →
  ContinuousOn v {g | IsUnit g.det} → PhiOf μ v Φ → PhiOf μ (unitaryGroupAverage ν α v) (PhiAvg ν α Φ)

def UnitaryAverageDerivativeDecay : Prop := ∀ (N κ : ℕ) (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ))
  (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ)) (α : Matrix.unitaryGroup (Fin N) ℂ → ℂ)
  (v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ), 0 < N → IsProbabilityMeasure μ → IsProbabilityMeasure ν → Continuous α →
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} → PhiOf μ v Φ → Decay κ Φ →
  Decay κ (PhiAvg ν α Φ)

def UnitaryAverageWhittakerNonzero : Prop := ∀ N : ℕ, 0 < N → ∃ κ₀ : ℕ, ∀ (l : Fin N → ℤ) (κ : ℕ), κ₀ ≤ κ → 1 ≤ κ →
  (∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i) →
  ∀ μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ), IsProbabilityMeasure μ → μ.IsMulRightInvariant →
  ∀ ψ : AddChar ℂ Circle, Continuous ψ → ψ ≠ 1 → (∀ x : ℝ, ψ (x : ℂ) = 1) →
  ∀ ν : Measure (Matrix.unitaryGroup (Fin N) ℂ), IsProbabilityMeasure ν → ν.IsMulLeftInvariant →
    ν.IsMulRightInvariant →
  ∀ v Φ : Matrix (Fin N) (Fin N) ℂ → ℂ, IsInPrincipalSeries l v → ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} →
    PhiOf μ v Φ → Decay κ Φ → WPhiInf ψ Φ = 1 →
    ∃ α : Matrix.unitaryGroup (Fin N) ℂ → ℂ, IsUnitaryEntryPolynomial α ∧ Continuous α ∧ WPhiInf ψ (PhiAvg ν α Φ) ≠ 0

def TestFunctionOfUnitaryAverage : Prop := HaarUSt → UnitaryAverageKFinite → UnitaryAveragePeriodFubini → UnitaryAverageDerivativeDecay → UnitaryAverageWhittakerNonzero → ArchimedeanTestFunctionOfWeak
def L2HaarU : Prop := HaarUSt
def UnitaryAverageKFiniteClaim : Prop := UnitaryAverageKFinite
def UnitaryAveragePeriodFubiniClaim : Prop := UnitaryAveragePeriodFubini
def UnitaryAverageDecayClaim : Prop := UnitaryAverageDerivativeDecay
def UnitaryAverageNonzeroClaim : Prop := UnitaryAverageWhittakerNonzero
end ArtinGalois.EllipticWhittakerLocal
