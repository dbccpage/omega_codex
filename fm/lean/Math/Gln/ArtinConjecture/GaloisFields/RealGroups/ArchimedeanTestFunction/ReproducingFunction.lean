import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.Steps
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def RightConvolutionAction {N : ℕ} (h v : Matrix (Fin N) (Fin N) ℂ → ℂ) (g : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∫ x : Fin N → Fin N → ℂ, h (Matrix.of x) * v (g * Matrix.of x)

def ReproducingTestFunctionExists : Prop := ∀ (N : ℕ) (l : Fin N → ℤ) (v : Matrix (Fin N) (Fin N) ℂ → ℂ), 0 < N → IsInPrincipalSeries l v → IsUnitaryGroupFinite v →
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} →
  ∃ h : Matrix (Fin N) (Fin N) ℂ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧ HasCompactSupport h ∧
    tsupport h ⊆ {x | IsUnit x.det} ∧ ∀ g : Matrix (Fin N) (Fin N) ℂ, IsUnit g.det → v g = RightConvolutionAction h v g

def HilbertNinetyUnitDet : Prop := ∀ (N : ℕ) (s : Matrix (Fin N) (Fin N) ℂ), s * s.map conj = 1 →
  ∃ g : Matrix (Fin N) (Fin N) ℂ, IsUnit g.det ∧ ‖g.det‖ = 1 ∧ g⁻¹ * g.map conj = s

def L2CmpSt : Prop := ∀ (N : ℕ) (K : Set (Matrix (Fin N) (Fin N) ℂ)), IsCompact K → K ⊆ {x | IsUnit x.det} →
  ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ s : Matrix (Fin N) (Fin N) ℂ, c * ArtinGalois.KA.entrywiseNorm s ≤ ArtinGalois.KA.entrywiseNorm (x⁻¹ * s * x.map conj)

def L2h : Prop := ReproducingTestFunctionExists
def HilbertNinetyUnitDetClaim : Prop := HilbertNinetyUnitDet
def L2Cmp : Prop := L2CmpSt
def DerivativeDecayOfReproducing : Prop := ArtinGalois.KA.IncreasingWeightHaarBound → OrthogonalPeriodWellDefined → ReproducingTestFunctionExists → HilbertNinetyUnitDet → L2CmpSt → OrthogonalPeriodDerivativeDecay
end ArtinGalois.EllipticWhittakerLocal
