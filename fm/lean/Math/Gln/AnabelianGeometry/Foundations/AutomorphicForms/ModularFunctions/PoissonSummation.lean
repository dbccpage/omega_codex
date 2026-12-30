import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.FourierExpansions
import Gln.AnabelianGeometry.Foundations.Valuations.Determinants.Statements

open NumberField Complex

set_option linter.unusedVariables false

namespace PadicSections.G.HilbertQuasimodularForms

noncomputable section

def dual {F : Type} [Field F] [NumberField F] (𝔞 : Ideal (𝓞 F)) : Set F :=
  {ξ | ∀ x ∈ 𝔞, ∃ n : ℤ, Algebra.trace ℚ F (ξ * (x : F)) = n}

def covol {F : Type} [Field F] [NumberField F] (𝔞 : Ideal (𝓞 F)) : ℝ :=
  (Ideal.absNorm 𝔞 : ℝ) * Real.sqrt |(NumberField.discr F : ℝ)|

def ThetaPoissonSummationAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (N : ℕ) : Prop :=
  ∀ z ∈ UpperHalfPlaneProduct F, ∀ 𝔞 : Ideal (𝓞 F), 𝔞 ≠ ⊥ → ∀ x₀ : F,
    ∑' x : 𝔞, eF ((((x : 𝓞 F) : F) + x₀) ^ 2) z =
      ((covol 𝔞 : ℝ) : ℂ)⁻¹ * (∏ τ : T F, (-2 * I * z τ) ^ (-1 / 2 : ℂ)) *
        ∑' ξ : dual 𝔞, cexp (2 * (Real.pi : ℂ) * I * ((Algebra.trace ℚ F ((ξ : F) * x₀) : ℚ) : ℂ)) *
          cexp (2 * (Real.pi : ℂ) * I * ∑ τ : T F, -(((τ (ξ : F) : ℝ) : ℂ) ^ 2) / (4 * z τ))

def PoissonSummationStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → ∀ N : ℕ, N ≠ 0 → ThetaPoissonSummationAt Ω abv hΩ N

def AlgebraicOverQuasimodularAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) : Prop :=
  ∀ (N N₁ : ℕ) (a : 𝓞 F → ℤ), 4 ∣ N → N ≠ 0 → N₁ ≠ 0 → HasHeckeRecurrence N a → HasAdicSeriesApproximation Ω abv N₁ a →
    ∃ (M E : ℕ) (w : ℤ) (Bs : Fin E → 𝓞 F → Ω), M ≠ 0 ∧ Bs ≠ 0 ∧
      (∀ i : Fin E, BoundedQuasimodularSeries Ω abv M (fun _ => w - 2 * ((i : ℕ) : ℤ)) (Bs i)) ∧
      ∀ z ∈ UpperHalfPlaneProduct F, ∑ i : Fin E, ev (fun ν => ((a ν : ℤ) : ℂ)) z ^ (i : ℕ) * ev (fun ν => ((Bs i ν : Ω) : ℂ)) z = 0

def ModularFunctionAlgebraicity : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → AlgebraicOverQuasimodularAt Ω abv hΩ

def NormProductApproximationAt {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) : Prop :=
  ∀ (N N₁ M : ℕ) (a : 𝓞 F → ℤ), 4 ∣ N → N₁ ≠ 0 → M ≠ 0 → HasHeckeRecurrence N a → HasAdicSeriesApproximation Ω abv N₁ a →
    ∃ (C : ℝ) (c : ℕ), ∀ E k : ℕ, ∃ D : ℕ,
      (D : ℝ) ≤ C * ((k : ℝ) + E + 2) * Real.log ((k : ℝ) + E + 2) ^ c ∧
      ∀ (i w : ℕ) (B : 𝓞 F → Ω), Odd i → i ≤ E → BoundedQuasimodularSeries Ω abv M (fun _ => (w : ℤ)) B →
        (∀ μ : 𝓞 F, abv (B μ) ≤ 1 ∧ (B μ ≠ 0 → (8 : 𝓞 F) ∣ μ)) →
        ∃ A : 𝓞 F → Ω, BoundedQuasimodularSeries Ω abv (N₁ * M) (fun _ => ((w + 2 * i + 2 * D : ℕ) : ℤ)) A ∧
          ∀ μ : 𝓞 F, abv (A μ) ≤ 1 ∧
            abv (((IntegerNormOfAlgebraicInteger μ ^ D : ℤ) : Ω) * (cv (fun ν => ((a ν : ℤ) : Ω)))^[i] B μ - A μ) ≤ abv 2 ^ k

def HilbertSeriesExpansionStatement : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv → NormProductApproximationAt Ω abv hΩ

def LocalizationImageSubalgebra {A 𝕃 : Type} [CommRing A] [Field 𝕃] [Algebra A 𝕃] (β : A) : Subalgebra A 𝕃 :=
  Algebra.adjoin A {y | ∃ s : A, s ∉ Ideal.span {β} ∧ y = (algebraMap A 𝕃 s)⁻¹}

def Gd {A 𝕃 : Type} [CommRing A] [Field 𝕃] [Algebra A 𝕃] (β : A) (x : 𝕃) : Prop :=
  ∃ R : Subalgebra (LocalizationImageSubalgebra (𝕃 := 𝕃) β) 𝕃, x ∈ R ∧ Module.Finite (LocalizationImageSubalgebra (𝕃 := 𝕃) β) R ∧
    Algebra.FormallyUnramified (LocalizationImageSubalgebra (𝕃 := 𝕃) β) R

def U0 : Prop :=
  ∀ (σ : Type) [Fintype σ] (k : Type) [Field k] [CharZero k] (𝕃 : Type) [Field 𝕃] [Algebra (MvPolynomial σ k) 𝕃],
    Function.Injective (algebraMap (MvPolynomial σ k) 𝕃) →
    ∀ x : 𝕃, IsAlgebraic (MvPolynomial σ k) x →
      {I : Ideal (MvPolynomial σ k) | ∃ β, Prime β ∧ I = Ideal.span {β} ∧ ¬ Gd β x}.Finite

def U1 : Prop :=
  ∀ (σ : Type) [Fintype σ] (k : Type) [Field k] [CharZero k] (𝕃 : Type) [Field 𝕃]
    [Algebra (MvPowerSeries σ k) 𝕃] [Algebra (MvPolynomial σ k) 𝕃],
    Function.Injective (algebraMap (MvPowerSeries σ k) 𝕃) →
    (∀ p : MvPolynomial σ k, algebraMap (MvPolynomial σ k) 𝕃 p =
      algebraMap (MvPowerSeries σ k) 𝕃 (p : MvPowerSeries σ k)) →
    ∀ x : MvPowerSeries σ k, (∀ β : MvPolynomial σ k, Prime β → Gd β (algebraMap (MvPowerSeries σ k) 𝕃 x)) →
      ∃ p : MvPolynomial σ k, (p : MvPowerSeries σ k) = x

def TranslateAssociateIsUnitAt (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ star : GL (Fin 2) F → P F ≃+* P F, StarSpec star →
    ∀ (ϖ : 𝓞 F) (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (M : ℕ) (β : P F), ϖ ≠ 0 → ¬ IsUnit ϖ → IsFiniteIndexInModularGroup Δ → M ≠ 0 → β ≠ 0 →
      (∀ g : GL (Fin 2) F,
          ((∃ γ ∈ Δ, g = Matrix.SpecialLinearGroup.toGL γ) ∨
            ∃ (n : ℕ) (x : 𝓞 F), (g : Matrix (Fin 2) (Fin 2) F) = !![1, (M : F) * (x : F) / (ϖ : F) ^ n; 0, 1]) →
          Associated (star g β) β) →
        IsUnit β

def TranslateAssociateIsUnit : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F → TranslateAssociateIsUnitAt F

def am {F : Type} [Field F] [NumberField F] (ν : 𝓞 F) : ℤ :=
  ∑ᶠ (p : 𝓞 F × 𝓞 F) (_ : p ∈ {p : 𝓞 F × 𝓞 F | (4 : 𝓞 F) ∣ p.1 - 1 ∧ (4 : 𝓞 F) ∣ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = ν}),
    IntegerNormOfAlgebraicInteger p.1

def ModularFunctionUniversalStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv →
    am (F := F) 1 = 1 ∧ (∃ N₁ : ℕ, N₁ ≠ 0 ∧ HasAdicSeriesApproximation Ω abv N₁ (am (F := F))) ∧
      ∀ p : ℕ, p % 4 = 3 → Odd (Module.finrank ℚ F) → Prime ((p : ℕ) : 𝓞 F) → HasHeckeRecurrence 4 (am (F := F))

def ModularFunctionExistenceStatement : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω), Dat F Ω abv ∧ Odd (Module.finrank ℚ F) ∧ Prime (7 : 𝓞 F)

def ModularFunctionSixPartImplication : Prop := F0 → ReductionTheoryTotallyReal → FourierExpansionCauchyBound → DmL → FourierExpansionAuxiliaryProperty → DmB → M0

def AlgebraicOverQuasimodularOfParts : Prop :=
  MD.ValuationDeterminants.SpanOrdersEnumeration → MD.ValuationDeterminants.DeterminantOrderBound → MD.ValuationDeterminants.IndependenceOfDistinctMaxima → MD.ValuationDeterminants.NormLowerBoundAbsoluteValue → Q1 → ModularFunctionDimensionBound → QuasimodularSeriesLemma → ST → HilbertSeriesExpansionStatement → ModularFunctionAlgebraicity

def AcOf : Prop := F0 → Q2F → TotallyRealFunctionFieldProperty

def TranslateAssociateIsUnitOfParts : Prop := F0 → TotallyRealFunctionFieldProperty → TranslateAssociateIsUnit

def ModularFunctionUniversalOfPoisson : Prop := Q1 → PoissonSummationStatement → ModularFunctionUniversalStatement

def NormProductApproximationOfParts : Prop := Q1 → HilbertSeriesExpansionStatement

end

end PadicSections.G.HilbertQuasimodularForms
