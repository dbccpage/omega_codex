import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

def LocalFunctionalEquationAt {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) (f : Form k) (c : ℤ → ℂ) (M : (Ad k)ˣ) (φ : G k f.n → ℂ) (C : ℂ) : Prop :=
  ∀ ψ ∈ LevelPartOfTranslateSpan v M φ, ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, IsCongruenceBiInvariant v (pv v M.val) Ψ → ∀ P Q P' Q' Pg Qg, Rep v f.n (tc v μ Ψ ψ) P Q → Rep v f.n (tc v μ (ConjTransposeFourierTransform v μ Ψ) ψ) P' Q' → Rep v f.n c Pg Qg →
    ∀ X : ℂ, X ≠ 0 → C * P.eval X * Qg.eval X * conj (Q'.eval (conj (1 / (q v * X)))) = Pg.eval X * Q.eval X * conj (P'.eval (conj (1 / (q v * X))))

def LaurentSeriesPoleClearing : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t : ℤ → ℂ) (P Q D : ℂ[X]) (e₀ : ℤ), 1 < q v → (∀ e < e₀, t e = 0) → Rep v n t P Q → (∀ x : ℂ, x ≠ 0 → Q.rootMultiplicity x ≤ D.rootMultiplicity x + P.rootMultiplicity x) →
  ∃ e₁ : ℤ, ∀ e > e₁, ∑ i ∈ Finset.range (D.natDegree + 1), D.coeff i * qe v n 0 (-(i : ℤ)) * t (e - i) = 0
def St_o2q : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) o (A : Multiset ℂ) (c : ℤ → ℂ) M φ (C : ℂ), HasRationalZetaIntegral v f o → HasScalarZetaCoefficients v μ f c → (∀ z ≠ 0, o z ≤ A.count z) → InCuspidalClass f φ → Lev Set.univ M φ → IsSimpleVector v M φ → ‖pv v M.val‖ < 1 → C ≠ 0 → LocalFunctionalEquationAt v μ f c M φ C →
  ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, IsCongruenceBiInvariant v (pv v M.val) Ψ → ∀ ψ ∈ LevelPartOfTranslateSpan v M φ, ∃ e₁ : ℤ, ∀ e > e₁, TranslatedInnerProduct (TA v μ A Ψ e ψ) ψ 1 = 0

end GeneralLinearForms.LocalZetaFunction
