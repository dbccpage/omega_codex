import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.UnitaryAveraging
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def UnitaryAverageKFiniteSupportedOnGL : Prop := ∀ (N : ℕ) (l : Fin N → ℤ) (ν : Measure (Matrix.unitaryGroup (Fin N) ℂ))
  (α : Matrix.unitaryGroup (Fin N) ℂ → ℂ) (v : Matrix (Fin N) (Fin N) ℂ → ℂ), 0 < N →
  IsProbabilityMeasure ν → ν.IsMulLeftInvariant → ν.IsMulRightInvariant → IsUnitaryEntryPolynomial α → IsInPrincipalSeries l v →
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} → (∀ g : Matrix (Fin N) (Fin N) ℂ, ¬ IsUnit g.det → v g = 0) →
  IsInPrincipalSeries l (unitaryGroupAverage ν α v) ∧ IsUnitaryGroupFinite (unitaryGroupAverage ν α v) ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (unitaryGroupAverage ν α v) {g | IsUnit g.det}

def TestFunctionOfAverageSupportedOnGL : Prop := HaarUSt → UnitaryAverageKFiniteSupportedOnGL → UnitaryAveragePeriodFubini → UnitaryAverageDerivativeDecay → UnitaryAverageWhittakerNonzero → ArchimedeanTestFunctionOfWeak
def UnitaryAverageSupportedOnGLClaim : Prop := UnitaryAverageKFiniteSupportedOnGL
end ArtinGalois.EllipticWhittakerLocal
