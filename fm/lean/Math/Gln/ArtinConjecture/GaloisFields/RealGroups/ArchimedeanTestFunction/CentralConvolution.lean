import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.ReproducingFunction
set_option autoImplicit false
open Matrix MeasureTheory Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

def TestGL {N : ℕ} (h : Matrix (Fin N) (Fin N) ℂ → ℂ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧ HasCompactSupport h ∧ tsupport h ⊆ {x | IsUnit x.det}
def IsUnitaryConjInvariant {N : ℕ} (h : Matrix (Fin N) (Fin N) ℂ → ℂ) : Prop :=
  ∀ k ∈ Matrix.unitaryGroup (Fin N) ℂ, ∀ x, h (k * x * star k) = h x
def matrixConvolution {N : ℕ} (h₁ h₂ : Matrix (Fin N) (Fin N) ℂ → ℂ) (y : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∫ x : Fin N → Fin N → ℂ, h₁ (Matrix.of x) * h₂ ((Matrix.of x)⁻¹ * y) *
    ((‖(Matrix.of x).det‖ : ℂ) ^ (-(2 * (N : ℂ))))

def TestFunctionConvolution : Prop := ∀ (N : ℕ) (h₁ h₂ : Matrix (Fin N) (Fin N) ℂ → ℂ), TestGL h₁ → TestGL h₂ →
  TestGL (matrixConvolution h₁ h₂) ∧ (IsUnitaryConjInvariant h₁ → IsUnitaryConjInvariant h₂ → IsUnitaryConjInvariant (matrixConvolution h₁ h₂)) ∧
  ∀ v : Matrix (Fin N) (Fin N) ℂ → ℂ, ContinuousOn v {g | IsUnit g.det} → ∀ g : Matrix (Fin N) (Fin N) ℂ, IsUnit g.det →
    RightConvolutionAction h₁ (RightConvolutionAction h₂ v) g = RightConvolutionAction (matrixConvolution h₁ h₂) v g
def UnitaryCentralApproximateIdentity : Prop := ∀ (N : ℕ), 0 < N → ∃ φ : ℕ → Matrix (Fin N) (Fin N) ℂ → ℂ, (∀ n, TestGL (φ n) ∧ IsUnitaryConjInvariant (φ n)) ∧
  ∀ v : Matrix (Fin N) (Fin N) ℂ → ℂ, ContinuousOn v {g | IsUnit g.det} → ∀ g : Matrix (Fin N) (Fin N) ℂ, IsUnit g.det →
    Tendsto (fun n => RightConvolutionAction (φ n) v g) atTop (𝓝 (v g))
def PrincipalSeriesAdmissible : Prop := ∀ (N : ℕ) (l : Fin N → ℤ) (v : Matrix (Fin N) (Fin N) ℂ → ℂ), 0 < N → IsInPrincipalSeries l v → IsUnitaryGroupFinite v →
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v {g | IsUnit g.det} →
  ∃ E : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ → ℂ), FiniteDimensional ℂ E ∧ v ∈ E ∧
    (∀ w ∈ E, ContinuousOn w {g | IsUnit g.det}) ∧
    ∀ h, TestGL h → IsUnitaryConjInvariant h → ∀ w ∈ E, ∃ w' ∈ E, ∀ g : Matrix (Fin N) (Fin N) ℂ, IsUnit g.det → RightConvolutionAction h w g = w' g
def ConvolutionCayleyHamilton : Prop := ∀ (N : ℕ) (E : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ → ℂ)), FiniteDimensional ℂ E →
  (∀ w ∈ E, ContinuousOn w {g | IsUnit g.det}) →
  ∀ φ : ℕ → Matrix (Fin N) (Fin N) ℂ → ℂ, (∀ n, TestGL (φ n) ∧ IsUnitaryConjInvariant (φ n)) →
  (∀ w ∈ E, ∀ g : Matrix (Fin N) (Fin N) ℂ, IsUnit g.det → Tendsto (fun n => RightConvolutionAction (φ n) w g) atTop (𝓝 (w g))) →
  (∀ h, TestGL h → IsUnitaryConjInvariant h → ∀ w ∈ E, ∃ w' ∈ E, ∀ g : Matrix (Fin N) (Fin N) ℂ, IsUnit g.det → RightConvolutionAction h w g = w' g) →
  ∀ v ∈ E, ∃ h : Matrix (Fin N) (Fin N) ℂ → ℂ, TestGL h ∧ ∀ g : Matrix (Fin N) (Fin N) ℂ, IsUnit g.det → v g = RightConvolutionAction h v g

def TestFunctionConvolutionClaim : Prop := TestFunctionConvolution
def CentralApproximateIdentityClaim : Prop := UnitaryCentralApproximateIdentity
def PrincipalSeriesAdmissibleClaim : Prop := PrincipalSeriesAdmissible
def CayleyHamiltonOfConvolution : Prop := TestFunctionConvolution → ConvolutionCayleyHamilton
def ReproducingFunctionOfAdmissible : Prop := UnitaryCentralApproximateIdentity → PrincipalSeriesAdmissible → ConvolutionCayleyHamilton → ReproducingTestFunctionExists
end ArtinGalois.EllipticWhittakerLocal
