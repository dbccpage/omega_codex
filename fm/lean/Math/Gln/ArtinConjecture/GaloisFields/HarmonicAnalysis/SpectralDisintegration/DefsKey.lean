import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.JointSpectralRepresentation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.JointSpectralRepresentation
open ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kd ArtinGalois.AutomorphicHeckeAnalysis.Kx
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

def SmoothingAdjointOnSphericalClosure : Prop := ApproximateIdentityL2 → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) Φ Rop, IsCalc Z Sg Φ Rop → ∀ β, IsAdelicTestFunction₂ Sg β →
    IsAdelicTestFunction₂ Sg (fun g => star (β g⁻¹)) ∧ (∀ f ∈ SphericalClosedSpan Z Sg, Rop β f ∈ SphericalClosedSpan Z Sg) ∧
    ∀ f ∈ SphericalClosedSpan Z Sg, ∀ f' ∈ SphericalClosedSpan Z Sg, inner ℂ (Rop β f) f' = inner ℂ f (Rop (fun g => star (β g⁻¹)) f')

def SymmetricOperatorSpectralRep : Prop := SpecThm → BilinearSpectralMeasure → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) Φ Rop, IsCalc Z Sg Φ Rop → (∀ G, IsBoundedMeasurable₃ G → ∀ f ∈ SphericalClosedSpan Z Sg, Φ G f ∈ SphericalClosedSpan Z Sg) →
  ∀ T : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z, (∀ f ∈ SphericalClosedSpan Z Sg, T f ∈ SphericalClosedSpan Z Sg) →
  (∀ f ∈ SphericalClosedSpan Z Sg, ∀ f' ∈ SphericalClosedSpan Z Sg, inner ℂ (T f) f' = inner ℂ f (T f')) → (∀ G, IsBoundedMeasurable₃ G → Commute T (Φ G)) →
  ∀ u ∈ SphericalClosedSpan Z Sg, ∃ (ν : Measure (Dat k × ℂ)) (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z), IsJointSpectralRepresentation Z Sg Φ T u ν U

def MomentsDetermineMeasure : Prop := ∀ (X : Type) [MeasurableSpace X] (P : Measure ℂ) [IsFiniteMeasure P] (ρ : Measure X)
  [IsFiniteMeasure ρ] (d : X → ℂ) (G₀ : X → ℝ) (R : ℝ), Measurable d → (∀ x, ‖d x‖ ≤ 1) → Measurable G₀ →
  (∀ x, |G₀ x| ≤ R) → (∀ᵐ z ∂P, ‖z‖ ≤ R) →
  (∀ n m : ℕ, ∫ z, z ^ n * (starRingEnd ℂ z) ^ m ∂P = ∫ x, (G₀ x : ℂ) ^ (n + m) * d x ∂ρ) →
  ∀ f : ℂ → ℂ, IsBoundedMeasurable₃ f → ∫ z, f z ∂P = ∫ x, f (G₀ x) * d x ∂ρ

def IsometryExtendsToL2 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] (H : Type)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (V : (Y → ℂ) → H),
  (∀ φ ψ, IsBoundedMeasurable₃ φ → IsBoundedMeasurable₃ ψ → V (φ + ψ) = V φ + V ψ) → (∀ (c : ℂ) φ, IsBoundedMeasurable₃ φ → V (c • φ) = c • V φ) →
  (∀ φ, IsBoundedMeasurable₃ φ → ‖V φ‖ ^ 2 = ∫ y, ‖φ y‖ ^ 2 ∂ν) →
  ∃ U : Lp ℂ 2 ν →L[ℂ] H, (∀ f, ‖U f‖ = ‖f‖) ∧ ∀ φ, IsBoundedMeasurable₃ φ → U (SquareIntegrableClass ν φ) = V φ

end ArtinGalois.AutomorphicHeckeAnalysis.JointSpectralRepresentation
