import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ZetaIntegralAtPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

def eulerPolynomial₃ (A : Multiset ℂ) : ℂ[X] := (A.map fun z => 1 - Polynomial.C z * Polynomial.X).prod
def TA {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ} (μ : Measure (v.adicCompletion k)) (A : Multiset ℂ) (Ψ : Mx n (v.adicCompletion k) → ℂ) (e : ℤ) (φ : G k n → ℂ) : G k n → ℂ :=
  ∑ i ∈ Finset.range (A.card + 1), ((eulerPolynomial₃ A).coeff i * qe v n 0 (-(i : ℤ))) • LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation (e - i) Ψ) φ

def MatrixCoefficientSeriesRational : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) φ, InCuspidalClass f φ → ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, ∃ P Q : ℂ[X], Rep v f.n (tc v μ Ψ φ) P Q ∧ ∀ α, α ≠ 0 → ¬ Ray v f α → Q.eval α⁻¹ ≠ 0
def ZerosPolesFromFunctionalEquations : Prop := ∀ (Q : ℝ) (ζ r₀ r₁ : ℂ) (𝒜 ℬ Z₀ Z₁ Z : ℂ → ℂ) (σ : ℝ) (Pg Qg P Q' P' Q'' : ℂ[X]), 1 < Q → ‖ζ‖ = 1 → r₀ ≠ 0 → r₁ ≠ 0 → Differentiable ℂ Z₀ → Differentiable ℂ Z₁ → Differentiable ℂ Z →
  Qg ≠ 0 → Q' ≠ 0 → Q'' ≠ 0 → (∃ s₀ : ℂ, σ < s₀.re ∧ 𝒜 s₀ ≠ 0) → (∀ s : ℂ, σ < s.re → ∀ X : ℂ, X = (Q : ℂ) ^ (-s) → Qg.eval (ζ * X) ≠ 0 ∧ Qg.eval (ζ * conj X) ≠ 0 ∧ Q'.eval (ζ * X) ≠ 0 ∧ Q''.eval (ζ * conj X) ≠ 0 ∧
    Z₀ s = r₀ * 𝒜 s ∧ Z₀ (1 - s) = conj (Pg.eval (ζ * conj X) / Qg.eval (ζ * conj X)) * ℬ s ∧ Z₁ s = Pg.eval (ζ * X) / Qg.eval (ζ * X) * 𝒜 s ∧ Z₁ (1 - s) = r₁ * ℬ s ∧
    Z s = P.eval (ζ * X) / Q'.eval (ζ * X) * 𝒜 s ∧ Z (1 - s) = conj (P'.eval (ζ * conj X) / Q''.eval (ζ * conj X)) * ℬ s) →
  Pg ≠ 0 ∧ ∀ X : ℂ, X ≠ 0 → r₁ * P.eval X * Qg.eval X * conj (Q''.eval (conj (1 / (Q * X)))) = Pg.eval X * Q'.eval X * conj (P'.eval (conj (1 / (Q * X))))
def LocalFunctionalEquationEigenform : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) (c : ℤ → ℂ) (M₀ : (Ad k)ˣ), Eigen f → HasScalarZetaCoefficients v μ f c → c ≠ 0 ∧ ∃ M φ, (∀ u, ‖pv u M.val‖ ≤ ‖pv u M₀.val‖) ∧ ‖pv v M.val‖ < 1 ∧ pv v M.val ≠ 0 ∧ InCuspidalClass f φ ∧ IsSimpleVector v M φ ∧
  ∃ C : ℂ, C ≠ 0 ∧ ∀ ψ ∈ LevelPartOfTranslateSpan v M φ, ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, IsCongruenceBiInvariant v (pv v M.val) Ψ → ∀ P Q P' Q' Pg Qg, Rep v f.n (tc v μ Ψ ψ) P Q → Rep v f.n (tc v μ (ConjTransposeFourierTransform v μ Ψ) ψ) P' Q' → Rep v f.n c Pg Qg →
    ∀ X : ℂ, X ≠ 0 → C * P.eval X * Qg.eval X * conj (Q'.eval (conj (1 / (q v * X)))) = Pg.eval X * Q.eval X * conj (P'.eval (conj (1 / (q v * X))))
def RationalFunctionZeroHeightBound : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) o, Eigen f → HasRationalZetaIntegral v f o → ∀ z ≠ 0, o z < 0 → 1 / 2 < ht v z
def St_o2E : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) o (A : Multiset ℂ) (M₀ : (Ad k)ˣ), Eigen f → HasRationalZetaIntegral v f o → (∀ z ≠ 0, o z ≤ A.count z) → ∃ M φ, (∀ u, ‖pv u M.val‖ ≤ ‖pv u M₀.val‖) ∧ ‖pv v M.val‖ < 1 ∧ pv v M.val ≠ 0 ∧ InCuspidalClass f φ ∧
  ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, IsCongruenceBiInvariant v (pv v M.val) Ψ → ∃ e₁ : ℤ, ∀ e > e₁, ∀ ψ ∈ LevelPartOfTranslateSpan v M φ, TA v μ A Ψ e ψ = 0
def St_o2s : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) o (A : Multiset ℂ), HasRationalZetaIntegral v f o → (∀ z ≠ 0, o z ≤ A.count z) → ∀ φ, InCuspidalClass f φ → ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, ∃ e₁ : ℤ, ∀ e > e₁, TA v μ A Ψ e φ = 0
def RayWhittakerCoefficient : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) α, Ray v f α → ∃ φ, InCuspidalClass f φ ∧ ∃ Ψ ∈ TsF (v.adicCompletion k) f.n, ∃ (y : G k f.n) (w : ℂ), w ≠ 0 ∧
  ∀ e : ℤ, 0 ≤ e → co 1 0 (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) φ) y = w * (α * qe v f.n 0 (-1)) ^ e
def RayGivesPole : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) o α, HasRationalZetaIntegral v f o → Ray v f α → 0 < o α

end GeneralLinearForms.LocalZetaFunction
