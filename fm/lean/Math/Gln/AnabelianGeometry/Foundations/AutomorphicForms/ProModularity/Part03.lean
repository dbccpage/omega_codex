import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.LinearForm
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.QuasimodularAlgebraicity

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PadicProModularity

open Classical Finset NumberField
open HilbertQuasimodularForms (T UpperHalfPlaneProduct Γ IsFiniteIndexInModularGroup IntegerNormOfAlgebraicInteger Pos IsTotallyPositiveElement ev HasPolynomialTraceGrowth IsQuasimodular₂ BoundedQuasimodularSeries IsHilbertModular emb cv FourierExpansionInjectiveAt QuasimodularDimensionBoundAt MaximalCoeffSmallTraceAt)

section
variable (l : ℕ) [Fact l.Prime]

def IsCoefficientFieldPadicDatum (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ) (j : Ω →+* PadicAlgCl l) : Prop :=
  IsTotallyReal F ∧ 2 ≤ Module.finrank ℚ F ∧ NumberField Ω ∧ ∀ x, abv x = ‖j x‖

def N1 {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (μ : 𝓞 F) : Prop :=
  ∀ τ : T F, abv (emb Ω hΩ τ μ - 1) ≤ abv ((4 * l : ℕ) : Ω)

def HasLargeIntegralFamilies {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) : Prop :=
  ∃ M w₀ d₀ c : ℕ, M ≠ 0 ∧ ∀ d i : ℕ, d₀ ≤ d → ∃ (n : ℕ) (A : Fin n → 𝓞 F → ℤ),
    (d : ℝ) ^ ((2 * Module.finrank ℚ F : ℕ) - 1 / 4 : ℝ) ≤ (n : ℝ) ∧
    LinearIndependent Ω (fun p μ => ((A p μ : ℤ) : Ω)) ∧
    ∀ p, BoundedQuasimodularSeries Ω abv M (fun _ => ((w₀ + 2 * d + 2 * i : ℕ) : ℤ)) (fun μ => ((A p μ : ℤ) : Ω)) ∧
      ∀ μ, (A p μ ≠ 0 → N1 l Ω abv hΩ μ) ∧ |A p μ| ≤ ((c : ℤ) * ((d : ℤ) + |HilbertQuasimodularForms.Tr μ|)) ^ (c * (d + i))

def SeriesRelationProperty : Prop := ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (j : Ω →+* PadicAlgCl l), IsCoefficientFieldPadicDatum l F Ω abv j →
  (∀ N : ℕ, N ≠ 0 → FourierExpansionInjectiveAt Ω abv hΩ N ∧ QuasimodularDimensionBoundAt Ω abv hΩ N ∧ MaximalCoeffSmallTraceAt Ω abv hΩ N) ∧ HasLargeIntegralFamilies l Ω abv hΩ

def IsBoundedApproximableSeries {F : Type} [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (j : Ω →+* PadicAlgCl l) (N₁ : ℕ) (V : T F → ℤ) (e : T F → ℕ)
    (a : 𝓞 F → Ω) : Prop :=
  (∀ ν, abv (a ν) ≤ 1 ∧ (a ν ≠ 0 → Pos ν ∧ N1 l Ω abv hΩ ν)) ∧ ∃ (C : ℝ) (c : ℕ), ∀ k : ℕ, ∃ (d : ℕ) (A : 𝓞 F → Ω),
    (d : ℝ) ≤ C * ((k : ℝ) + 2) * Real.log ((k : ℝ) + 2) ^ c ∧
    BoundedQuasimodularSeries Ω abv N₁ (fun τ => V τ + (e τ : ℤ) + 2 * (d : ℤ)) A ∧
    ∀ ν, (A ν ≠ 0 → N1 l Ω abv hΩ ν) ∧ ∀ s, IsSqrtNearOne l s (j (∏ τ : T F, emb Ω hΩ τ ν ^ e τ)) →
      ‖j (a ν * ((IntegerNormOfAlgebraicInteger ν : ℤ) : Ω) ^ d) * s - j (A ν)‖ ≤ ‖(l : PadicAlgCl l)‖ ^ k
end

def CoefficientFieldValuesLemma : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (j : Ω →+* PadicAlgCl l),
  IsCoefficientFieldPadicDatum l F Ω abv j → (∀ N : ℕ, N ≠ 0 → FourierExpansionInjectiveAt Ω abv hΩ N) → ∀ (N₁ M : ℕ) (V : T F → ℤ) (e : T F → ℕ) (a : 𝓞 F → Ω),
  N₁ ≠ 0 → M ≠ 0 → IsBoundedApproximableSeries l Ω abv hΩ j N₁ V e a → ∃ (C : ℝ) (c : ℕ), ∀ E k : ℕ, ∃ D : ℕ,
    (D : ℝ) ≤ C * ((k : ℝ) + E + 2) * Real.log ((k : ℝ) + E + 2) ^ c ∧
    ∀ (i : ℕ) (w : T F → ℤ) (B : 𝓞 F → Ω), 4 * l ∣ i → i ≤ E → BoundedQuasimodularSeries Ω abv M w B →
      (∀ μ, abv (B μ) ≤ 1 ∧ (B μ ≠ 0 → N1 l Ω abv hΩ μ)) →
      ∃ A : 𝓞 F → Ω, BoundedQuasimodularSeries Ω abv (N₁ * M) (fun τ => w τ + (i : ℤ) * V τ + 2 * (D : ℤ)) A ∧
        ∀ μ, abv (A μ) ≤ 1 ∧ abv (((IntegerNormOfAlgebraicInteger μ : ℤ) : Ω) ^ D * (cv a)^[i] B μ - A μ) ≤ abv (l : Ω) ^ k

def HasQuasimodularRelation {F : Type} [Field F] [NumberField F] (V : T F → ℤ) (a : 𝓞 F → ℂ) : Prop :=
  ∃ (M E : ℕ) (w : T F → ℤ) (B : Fin E → 𝓞 F → ℂ), M ≠ 0 ∧ B ≠ 0 ∧
    (∀ i : Fin E, HasPolynomialTraceGrowth (B i) ∧ ∃ Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ), IsQuasimodular₂ (Γ F M) (fun τ => w τ - ((i : ℕ) : ℤ) * V τ) (ev (B i)) Φ) ∧
    ∀ z ∈ UpperHalfPlaneProduct F, ∑ i : Fin E, ev a z ^ (i : ℕ) * ev (B i) z = 0

def RelationOfApproximation : Prop := ∀ (l : ℕ) [Fact l.Prime], SeriesRelationProperty l → ∀ (F : Type) [Field F] [NumberField F] (Ω : Subfield ℂ) (abv : AbsoluteValue Ω ℝ)
    (hΩ : ∀ (τ : T F) (x : F), ((τ x : ℝ) : ℂ) ∈ Ω) (j : Ω →+* PadicAlgCl l),
  IsCoefficientFieldPadicDatum l F Ω abv j → ∀ (N₁ : ℕ) (V : T F → ℤ) (e : T F → ℕ) (κ : ℕ) (a : 𝓞 F → Ω) (C : ℝ) (c : ℕ), N₁ ≠ 0 →
  (∀ τ, V τ + (e τ : ℤ) = κ) → IsBoundedApproximableSeries l Ω abv hΩ j N₁ V e a →
  (∀ ν, IsIntegral ℤ (a ν) ∧ ∀ σ : Ω →+* ℂ, ‖σ (a ν)‖ ≤ (C * |((HilbertQuasimodularForms.Tr ν : ℤ) : ℝ)|) ^ c) →
  HasQuasimodularRelation V fun ν => ((a ν : Ω) : ℂ)

def UV : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ τ : T F, ∃ (M : ℕ) (h h' : (T F → ℂ) → ℂ), M ≠ 0 ∧ (∃ z ∈ UpperHalfPlaneProduct F, h z ≠ 0) ∧ (∃ z ∈ UpperHalfPlaneProduct F, h' z ≠ 0) ∧
    IsHilbertModular (Γ F M) (fun τ' => if τ' = τ then 2 else 1) h ∧ IsHilbertModular (Γ F M) (fun _ => 1) h'

def IsQuasimodularCoefficientSeries {F : Type} [Field F] [NumberField F] (V : T F → ℤ) (a : 𝓞 F → ℂ) : Prop :=
  ∃ (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ)), IsFiniteIndexInModularGroup Δ ∧ IsQuasimodular₂ Δ V (ev a) Φ

def TotallyRealSeriesPlaceLemma : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (V : T F → ℤ) (a : 𝓞 F → ℂ) (ϖ : 𝓞 F) (t n : ℂ), HasPolynomialTraceGrowth a → Pos ϖ → ¬ IsUnit ϖ → n ≠ 0 →
    (∀ ν, a (ν * ϖ ^ 2) + n * a ν = t * a (ν * ϖ)) → HasQuasimodularRelation V a → IsQuasimodularCoefficientSeries V a

def TotallyRealSubgroupSeriesLemma : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (Δ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (V : T F → ℤ) (h : (T F → ℂ) → ℂ) (Φ : MvPolynomial (T F) ((T F → ℂ) → ℂ)) (μ ξ : F), IsFiniteIndexInModularGroup Δ → IsTotallyPositiveElement μ → IsQuasimodular₂ Δ V h Φ →
    let b : (T F → ℂ) → (T F → ℂ) := fun z τ => (z τ + ((τ ξ : ℝ) : ℂ)) / ((τ μ : ℝ) : ℂ)
    ∃ (Δ' : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F)) (Φ' : MvPolynomial (T F) ((T F → ℂ) → ℂ)), IsFiniteIndexInModularGroup Δ' ∧ IsQuasimodular₂ Δ' V (h ∘ b) Φ' ∧
      ∀ (m : T F →₀ ℕ) (z : T F → ℂ), Φ'.coeff m z = (∏ τ : T F, ((τ μ : ℝ) : ℂ) ^ m τ) * Φ.coeff m (b z)

def IsCongruenceSupportedCompanion {F : Type} [Field F] [NumberField F] (N : ℕ) (V : T F → ℤ) (a a' : 𝓞 F → ℂ) : Prop :=
  HasPolynomialTraceGrowth a' ∧ IsQuasimodularCoefficientSeries V a' ∧ (∀ ν, a' ν ≠ 0 → (N : 𝓞 F) ∣ ν - 1) ∧ ∃ L : ℕ, L ≠ 0 ∧
    ∀ ν μ : 𝓞 F, Pos ν → Pos μ → (L : 𝓞 F) * (N : 𝓞 F) * ν ∣ μ - 1 → a' (ν * μ) = a' ν * a μ

def TotallyRealLevelSeriesLemma : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → 2 ≤ Module.finrank ℚ F →
  ∀ (N : ℕ) (V : T F → ℤ) (a : 𝓞 F → ℂ), 2 ≤ N → a 1 = 1 → IsCongruenceSupportedCompanion N V a a →
    ∃ ι : T F → ℕ, (∀ τ, 2 * (ι τ : ℤ) < V τ) ∧ ∀ a', IsCongruenceSupportedCompanion N V a a' → IsModularCoefficientSeries V ι a'

def SeriesRelationAtTwoReduction : Prop := MD.ValuationDeterminants.IndependenceOfDistinctMaxima → HilbertQuasimodularForms.Q1 → HilbertQuasimodularForms.ModularFunctionDimensionBound → HilbertQuasimodularForms.ST → HilbertQuasimodularForms.QuasimodularSeriesLemma → HilbertQuasimodularForms.PoissonSummationStatement → HilbertQuasimodularForms.TotallyRealFunctionFieldProperty → SeriesRelationProperty 2
def CoefficientFieldValuesReduction : Prop := SqrtPowerSeriesExpansion → CoefficientFieldValuesLemma
def RelationOfApproximationReduction : Prop := MD.ValuationDeterminants.SpanOrdersEnumeration → MD.ValuationDeterminants.DeterminantOrderBound → MD.ValuationDeterminants.NormLowerBoundAbsoluteValue → CoefficientFieldValuesLemma → RelationOfApproximation
def UVOf : Prop := HilbertQuasimodularForms.ExistsCoefficientFieldDatum → HilbertQuasimodularForms.PoissonSummationStatement → UV
def SubgroupSeriesLemmaReduction : Prop := HilbertQuasimodularForms.F0 → TotallyRealSubgroupSeriesLemma
def ProModularityPlaceReduction : Prop := HilbertQuasimodularForms.F0 → HilbertQuasimodularForms.U0 → HilbertQuasimodularForms.U1 → HilbertQuasimodularForms.TranslateAssociateIsUnit → HilbertQuasimodularForms.TotallyRealFunctionFieldProperty → HilbertQuasimodularForms.SeriesActionExtensionExists → HilbertQuasimodularForms.Y3 → HilbertQuasimodularForms.ExistsCoefficientFieldDatum → HilbertQuasimodularForms.Q1 → UV → TotallyRealSeriesPlaceLemma
def DPOf : Prop := HilbertQuasimodularForms.F0 → HilbertQuasimodularForms.Q2F → HilbertQuasimodularForms.ExistsCoefficientFieldDatum → HilbertQuasimodularForms.M0 → HilbertQuasimodularForms.FourierExpansionCauchyBound → HilbertQuasimodularForms.DmU → TotallyRealSubgroupSeriesLemma → TotallyRealLevelSeriesLemma

end PadicProModularity
end G
end PadicSections
