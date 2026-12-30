import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.GeneralizedEigenfunctions
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Kx
open ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kd
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def SphericalClosedSpan (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) : Submodule ℂ (FundamentalDomainL2 Z) :=
  (Submodule.span ℂ {f | ∃ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), f = hu.2.2.2.toLp u}).topologicalClosure

def SquareIntegrableClass {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (φ : Y → ℂ) : Lp ℂ 2 ν :=
  if h : MemLp φ 2 ν then h.toLp φ else 0

def KdN (Z : Fix k r) (Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) {n : ℕ}
    (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ) : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z :=
  ∑ i, Φ (m i) ∘L Rop (β i)

def KdT (Z : Fix k r) (Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) {n : ℕ}
    (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ) : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z :=
  (∑ j, Rop (fun g => star (β j g⁻¹)) ∘L Φ (star (m j))) ∘L KdN Z Φ Rop m β

def IsPowerSumDatumOff (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (x : Dat k) : Prop :=
  (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ ∀ j, x v j = ∑ i, t i ^ j

def IsJointSpectralRepresentation (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (T : FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z)
    (u : FundamentalDomainL2 Z) (ν : Measure (Dat k × ℂ)) (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z) : Prop :=
  IsFiniteMeasure ν ∧ (∀ f, ‖U f‖ = ‖f‖) ∧ (∀ f, U f ∈ SphericalClosedSpan Z Sg) ∧
  (∀ᵐ y ∂ν, IsPowerSumDatumOff Sg r y.1 ∧ ‖y.2‖ ≤ ‖T‖) ∧
  (∀ G φ, IsBoundedMeasurable₃ G → IsBoundedMeasurable₃ φ → U (SquareIntegrableClass ν (fun y => G y.1 * φ y)) = Φ G (U (SquareIntegrableClass ν φ))) ∧
  (∀ φ, IsBoundedMeasurable₃ φ → U (SquareIntegrableClass ν (fun y => y.2 * φ y)) = T (U (SquareIntegrableClass ν φ))) ∧
  U (SquareIntegrableClass ν 1) = u

def CalculusPreservesSphericalClosure : Prop := SpecThm → SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) Φ Rop, IsCalc Z Sg Φ Rop → ∀ G, IsBoundedMeasurable₃ G → ∀ f ∈ SphericalClosedSpan Z Sg, Φ G f ∈ SphericalClosedSpan Z Sg

def ExistsJointSpectralRepresentation : Prop := SpecThm → SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ),
  (∀ i, IsBoundedMeasurable₃ (m i) ∧ IsAdelicTestFunction₂ Sg (β i)) → ∀ Φ Rop, IsCalc Z Sg Φ Rop →
  (∀ G, IsBoundedMeasurable₃ G → ∀ f ∈ SphericalClosedSpan Z Sg, Φ G f ∈ SphericalClosedSpan Z Sg) → ∀ u ∈ SphericalClosedSpan Z Sg,
  ∃ (ν : Measure (Dat k × ℂ)) (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z), IsJointSpectralRepresentation Z Sg Φ (KdT Z Φ Rop m β) u ν U

def HaarPolynomialVolumeGrowth : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ Ω : Set (RamanujanSelberg.G k r), IsCompact Ω → ∃ B C : ℝ, ∀ T : ℝ, 1 ≤ T →
  Z.μ (Ω * {g | IsArchimedeanElement g ∧ htI g ≤ T} * Ω) ≤ ENNReal.ofReal (C * T ^ B)

def FibrewiseWeakEigenfunction : Prop := SpecThm → SatakeG → GE1 → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → HaarPolynomialVolumeGrowth → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ)
  (F : Dat k → ℂ), IsBoundedMeasurable₃ F → (∀ i, IsBoundedMeasurable₃ (m i) ∧ IsAdelicTestFunction₂ Sg (β i)) →
  ∀ Φ Rop, IsCalc Z Sg Φ Rop → (∀ G, IsBoundedMeasurable₃ G → ∀ f ∈ SphericalClosedSpan Z Sg, Φ G f ∈ SphericalClosedSpan Z Sg) →
  ∀ (w : RamanujanSelberg.G k r → ℂ) (hw : Z.L2 Sg w) (ν : Measure (Dat k × ℂ)) (U : Lp ℂ 2 ν →L[ℂ] FundamentalDomainL2 Z),
    IsJointSpectralRepresentation Z Sg Φ (KdT Z Φ Rop m β) (Φ (indicatorNeZero F) (hw.2.2.2.toLp w)) ν U →
    ∑ i, Φ (m i) (Rop (β i) (Φ (indicatorNeZero F) (hw.2.2.2.toLp w))) ≠ 0 →
    ∃ x, F x ≠ 0 ∧ ∃ (τ : ℂ) (e : RamanujanSelberg.G k r → ℂ), τ ≠ 0 ∧ IsWeakEigenfunction Z Sg m β x τ e

def FibrewiseOfVolumeGrowth : Prop := HaarPolynomialVolumeGrowth → CalculusPreservesSphericalClosure → FibrewiseWeakEigenfunction
def HaarPolynomialVolumeGrowthClaim : Prop := HaarPolynomialVolumeGrowth
def J : Prop := FibrewiseWeakEigenfunction → HaarPolynomialVolumeGrowth → ArtinGalois.AutomorphicHeckeAnalysis.Kd.WeakEigenfunctionOfUnimodular
end ArtinGalois.AutomorphicHeckeAnalysis.Kx
