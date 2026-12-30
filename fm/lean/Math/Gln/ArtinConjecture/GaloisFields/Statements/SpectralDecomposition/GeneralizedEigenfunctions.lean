import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.HeckeCalculus
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Kd
open ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def AdjointMulConvolutionSum (Z : Fix k r) {n : ℕ} (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ) (x : Dat k) (f : RamanujanSelberg.G k r → ℂ) :
    RamanujanSelberg.G k r → ℂ :=
  ∑ j, star (m j x) • Z.R (fun g => star (β j g⁻¹)) (∑ i, m i x • Z.R (β i) f)

def IsWeakEigenfunction [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) {n : ℕ} (m : Fin n → Dat k → ℂ)
    (β : Fin n → RamanujanSelberg.G k r → ℂ) (x : Dat k) (τ : ℂ) (e : RamanujanSelberg.G k r → ℂ) : Prop :=
  (∀ v ∈ Sg, x v = 0) ∧ (∀ v ∉ Sg, ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ ∀ j, x v j = ∑ i, t i ^ j) ∧
  AEStronglyMeasurable e Z.μ ∧
  (∀ Ω : Set (RamanujanSelberg.G k r), IsCompact Ω → ∃ A C : ℝ, ∀ a ∈ Ω, ∀ g, IsArchimedeanElement g →
    IntegrableOn (fun h => e (a * g * h)) Ω Z.μ ∧ ∫ h in Ω, ‖e (a * g * h)‖ ∂Z.μ ≤ C * htI g ^ A) ∧
  (∀ a : RationalGeneralLinear k r, ∀ᵐ g ∂Z.μ, e (a.1 * g) = e g) ∧
  (∀ v ∉ Sg, ∀ y ∈ RamanujanSelberg.KO v r, ∀ᵐ g ∂Z.μ, e (g * RamanujanSelberg.finitePlaceEmbedding v y) = e g) ∧
  (∀ v ∉ Sg, ∀ y, ∀ᵐ g ∂Z.μ, RamanujanSelberg.hecke v y e g = evX x v y⁻¹ * e g) ∧
  AdjointMulConvolutionSum Z m β x e =ᵐ[Z.μ] τ • e ∧ ¬ (e =ᵐ[Z.μ] 0)

def SmoothingWeakEigenfunction : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (m : Fin n → Dat k → ℂ)
  (β : Fin n → RamanujanSelberg.G k r → ℂ) (x : Dat k) (τ : ℂ) (e : RamanujanSelberg.G k r → ℂ), (∀ i, IsAdelicTestFunction₂ Sg (β i)) → τ ≠ 0 →
  IsWeakEigenfunction Z Sg m β x τ e → ∃ f, IsSmoothAutomorphicModerateGrowth f ∧ IsHeckeEigenfunctionAt Sg x f ∧ f ≠ 0 ∧ AdjointMulConvolutionSum Z m β x f = τ • f

def ExistsWeakEigenfunctionNonzero : Prop := SpecThm → SatakeG → GE1 → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ)
  (F : Dat k → ℂ), IsBoundedMeasurable₃ F → (∀ i, IsBoundedMeasurable₃ (m i) ∧ IsAdelicTestFunction₂ Sg (β i)) →
  ∀ Φ Rop, IsCalc Z Sg Φ Rop → ∀ (w : RamanujanSelberg.G k r → ℂ) (hw : Z.L2 Sg w),
    ∑ i, Φ (m i) (Rop (β i) (Φ (indicatorNeZero F) (hw.2.2.2.toLp w))) ≠ 0 →
    ∃ x, F x ≠ 0 ∧ ∃ (τ : ℂ) (e : RamanujanSelberg.G k r → ℂ), τ ≠ 0 ∧ IsWeakEigenfunction Z Sg m β x τ e

def WeakEigenfunctionOfUnimodular : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ExistsWeakEigenfunctionNonzero
def J : Prop := ExistsWeakEigenfunctionNonzero → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus.J
end ArtinGalois.AutomorphicHeckeAnalysis.Kd
