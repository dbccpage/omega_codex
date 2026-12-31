import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalMeanBound.DataAsRoots
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Lf
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGalois.AutomorphicHeckeAnalysis.Lc

def localWeightedDegree {sp : Prop} (ν : PlaceSide sp × ℕ+ →₀ ℕ) : ℕ := ν.sum fun sk e => (sk.2 : ℕ) * e
def localMonomial (n : ℕ) (sp : Prop) (ζ : ℂ) (ν : PlaceSide sp × ℕ+ →₀ ℕ) (g : grp n sp) : ℂ :=
  ν.prod fun sk e => LocalSideVariable n sp ζ sk.1 sk.2 g ^ e
def LocPoly (n : ℕ) (sp : Prop) (ζ : ℂ) (e : ℕ) : Submodule ℂ (grp n sp → ℂ) :=
  Submodule.span ℂ {h | ∃ ν : PlaceSide sp × ℕ+ →₀ ℕ, localWeightedDegree ν ≤ e ∧ h = localMonomial n sp ζ ν}

def LocalMeanWithTestPolynomial : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ∀ R : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ O K₁ : ℝ,
  ∀ (sp : Prop) (μ : Measure (grp n sp)), IsProbabilityMeasure μ → μ.IsMulLeftInvariant → ∀ ζ : Circle,
  ∃ (φ : ℕ → grp n sp → ℂ) (dg : ℕ → ℕ),
    (∀ j, Continuous (φ j)) ∧ (∀ j, ∃ C : ℝ, ∀ g, ‖φ j g‖ ≤ C) ∧
    (∀ j k, ∫ g, φ j g * conj (φ k g) ∂μ = if j = k then 1 else 0) ∧
    (∀ e, {j | dg j ≤ e}.Finite) ∧
    (∀ e, ∀ h ∈ LocPoly n sp (ζ : ℂ) e, ∀ j, e < dg j → ∫ g, h g * φ j g ∂μ = 0) ∧
    ∀ q : ℕ, 2 ≤ q → ∀ (m m' : ℕ) (A : Fin m → PlaceSide sp → Multiset ℂ) (B : Fin m' → PlaceSide sp → Multiset ℂ),
    (∀ s, ∑ a, (A a s).card ≤ R) → (∀ s, ∑ j, (B j s).card ≤ 2 * R) →
    (∀ a s, ∀ α ∈ A a s, ‖α‖ ≤ (q : ℝ) ^ (-th R)) → (∀ j s, ∀ β ∈ B j s, ‖β‖ ≤ (q : ℝ) ^ (-th (2 * R))) →
    ∃ c : ℕ → (Fin m → ℂ) × (Fin m' → ℂ) → ℂ, (∀ j, DifferentiableOn ℂ (c j) (Uset (th R) m m')) ∧
      (∀ z, Reg (th R) 0 z → ∀ e, ∀ h ∈ LocPoly n sp (ζ : ℂ) e,
        ∫ g, h g * LocalFactorOnLocalGroup n sp (ζ : ℂ) (PLc q A B z) g ∂μ = ∑' j, c j z * ∫ g, h g * φ j g ∂μ) ∧
      ∀ σ z, 0 ≤ σ → Reg (th R) σ z → ∀ s : Finset ℕ,
        ∑ j ∈ s, ‖c j z‖ ^ 2 * (q : ℝ) ^ (-2 * (σ + O) * dg j) ≤ 1 + K₁ * (q : ℝ) ^ (-2 : ℝ)

def FiniteMeanOfLocalMean : Prop := LocalMeanWithTestPolynomial → DatumIsPowerSumOfRoots → SmallPlacesMeanContinuation

def LocalPolynomialMeanClaim : Prop := LocalMeanWithTestPolynomial
def J2 : Prop := LocalMeanWithTestPolynomial → ArtinGalois.AutomorphicHeckeAnalysis.L6.FiniteProductMeanFormula


def J : Prop := ArtinGalois.AutomorphicHeckeAnalysis.L6.FiniteProductMeanFormula
end ArtinGalois.AutomorphicHeckeAnalysis.Lf
