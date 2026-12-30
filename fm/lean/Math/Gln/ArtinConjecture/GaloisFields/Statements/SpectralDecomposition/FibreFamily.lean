import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.JointSpectralRepresentation
import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.GeneralLinear
set_option autoImplicit false
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily
open ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kd ArtinGalois.AutomorphicHeckeAnalysis.Kx
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}
def IsWeakFibreFamily [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) {n : ℕ} (m : Fin n → Dat k → ℂ)
    (β : Fin n → RamanujanSelberg.G k r → ℂ) (x : Dat k) (τ : ℂ) (e : RamanujanSelberg.G k r → ℂ) : Prop :=
  (∀ v ∈ Sg, x v = 0) ∧ (∀ v ∉ Sg, ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ ∀ j, x v j = ∑ i, t i ^ j) ∧
  AEStronglyMeasurable e Z.μ ∧
  (∀ Ω : Set (RamanujanSelberg.G k r), IsCompact Ω → ∃ A C : ℝ, ∀ a ∈ Ω, ∀ g, IsArchimedeanElement g →
    IntegrableOn (fun h => e (a * g * h)) Ω Z.μ ∧ ∫ h in Ω, ‖e (a * g * h)‖ ∂Z.μ ≤ C * htI g ^ A) ∧
  (∀ a : RationalGeneralLinear k r, ∀ᵐ g ∂Z.μ, e (a.1 * g) = e g) ∧
  (∀ v ∉ Sg, ∀ y ∈ RamanujanSelberg.KO v r, ∀ᵐ g ∂Z.μ, e (g * RamanujanSelberg.finitePlaceEmbedding v y) = e g) ∧
  AdjointMulConvolutionSum Z m β x e =ᵐ[Z.μ] τ • e

def IsEvaluationFamily [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (T : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z)
    (ev : RamanujanSelberg.G k r → (FundamentalDomainL2 Z →L[ℂ] ℂ)) : Prop :=
  Continuous ev ∧
  (∀ Ω : Set (RamanujanSelberg.G k r), IsCompact Ω → ∃ A C : ℝ, ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ g, IsArchimedeanElement g → ‖ev (a * g * b)‖ ≤ C * htI g ^ A) ∧
  ∀ f ∈ SphericalClosedSpan Z Sg, ∃ hL : Z.L2 Sg (fun g => ev g f), hL.2.2.2.toLp (fun g => ev g f) = T f

def MeasurableFibreFamilyExists : Prop := GE1 → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → HaarPolynomialVolumeGrowth → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ),
  (∀ i, IsBoundedMeasurable₃ (m i) ∧ IsAdelicTestFunction₂ Sg (β i)) → ∀ Φ Rop, IsCalc Z Sg Φ Rop →
  (∀ G, IsBoundedMeasurable₃ G → ∀ f ∈ SphericalClosedSpan Z Sg, Φ G f ∈ SphericalClosedSpan Z Sg) → ∀ ev, IsEvaluationFamily Z Sg (KdT Z Φ Rop m β) ev →
  ∀ (u : FundamentalDomainL2 Z) (ν : Measure (Dat k × ℂ)) (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z), IsJointSpectralRepresentation Z Sg Φ (KdT Z Φ Rop m β) u ν U →
  ∃ E : Dat k × ℂ → RamanujanSelberg.G k r → ℂ, Measurable (Function.uncurry E) ∧ (∀ᵐ p ∂ν, IsWeakFibreFamily Z Sg m β p.1 p.2 (E p)) ∧
    (∀ᵐ g ∂Z.μ, MemLp (fun p => E p g) 2 ν) ∧
    ∀ φ, IsBoundedMeasurable₃ φ → ∀ᵐ g ∂Z.μ, ∫ p, E p g * φ p ∂ν = ev g (U (SquareIntegrableClass ν φ))

def FibreHeckeEigenvalues : Prop := SpecThm → SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ),
  (∀ i, IsBoundedMeasurable₃ (m i) ∧ IsAdelicTestFunction₂ Sg (β i)) → ∀ Φ Rop, IsCalc Z Sg Φ Rop →
  (∀ G, IsBoundedMeasurable₃ G → ∀ f ∈ SphericalClosedSpan Z Sg, Φ G f ∈ SphericalClosedSpan Z Sg) → ∀ ev, IsEvaluationFamily Z Sg (KdT Z Φ Rop m β) ev →
  ∀ (u : FundamentalDomainL2 Z) (ν : Measure (Dat k × ℂ)) (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z), IsJointSpectralRepresentation Z Sg Φ (KdT Z Φ Rop m β) u ν U →
  ∀ E : Dat k × ℂ → RamanujanSelberg.G k r → ℂ, Measurable (Function.uncurry E) → (∀ᵐ p ∂ν, IsWeakFibreFamily Z Sg m β p.1 p.2 (E p)) →
    (∀ᵐ g ∂Z.μ, MemLp (fun p => E p g) 2 ν) →
    (∀ φ, IsBoundedMeasurable₃ φ → ∀ᵐ g ∂Z.μ, ∫ p, E p g * φ p ∂ν = ev g (U (SquareIntegrableClass ν φ))) →
    ∀ᵐ p ∂ν, ∀ v ∉ Sg, ∀ y, ∀ᵐ g ∂Z.μ, RamanujanSelberg.hecke v y (E p) g = evX p.1 v y⁻¹ * E p g
end ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily
