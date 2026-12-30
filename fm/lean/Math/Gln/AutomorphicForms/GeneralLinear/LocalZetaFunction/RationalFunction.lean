import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TruncatedZetaOperators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

def HasScalarZetaCoefficients {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) (f : Form k) (c : ℤ → ℂ) : Prop := (∃ e₀ : ℤ, ∀ e < e₀, c e = 0) ∧
  ∀ φ, InCuspidalClass f φ → ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) φ g = c e * φ g
def qe {k : Type} [Field k] [NumberField k] (v : Pl k) (n : ℕ) (s : ℂ) (e : ℤ) : ℂ := exp (-(s - (n + 1) / 2) * e * Real.log (q v))

def ClassClosedUnderSpan : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k) φ ψ (S : Finset (Pl k)), InCuspidalClass f φ → ψ ∈ spn S φ → ψ ≠ 0 → InCuspidalClass f ψ
def EigenformClassNonempty : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (f : Form k), Eigen f → ∃ φ, InCuspidalClass f φ
def St_rat : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) φ, InCuspidalClass f φ → ∀ Ψ ∈ TsF (v.adicCompletion k) f.n,
  ∃ (l : ℂ[X]) (N : ℕ) (a : Fin N → ℤ) (e : Fin N → G k f.n → ℂ) (σ : ℝ), l ≠ 0 ∧ (∀ α, α ≠ 0 → ¬ Ray v f α → l.eval α⁻¹ ≠ 0) ∧ (∀ r, e r ∈ spn {v} φ) ∧
    ∀ s : ℂ, σ < s.re → ∀ g, l.eval (qs v s) * LocalGodementJacquetZeta μ (finitePlaceEmbedding v) Ψ φ s g = ∑ r, qs v s ^ a r * e r g
def St_gs1 : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) φ, InCuspidalClass f φ → ∃ (ψ : G k f.n → ℂ) (c : ℤ → ℂ), InCuspidalClass f ψ ∧
  ∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) ψ g = c e * ψ g
def EigenvaluesScalarOnClass : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) ψ (c : ℤ → ℂ), InCuspidalClass f ψ →
  (∀ᶠ R : ℝ in atTop, ∀ (e : ℤ) g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) ψ g = c e * ψ g) → HasScalarZetaCoefficients v μ f c
def ZetaIntegralSeriesExpansion : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) c φ, HasScalarZetaCoefficients v μ f c → InCuspidalClass f φ → ∀ᶠ R : ℝ in atTop, ∀ (s : ℂ) g, ((f.n : ℝ) + 1) / 2 ≤ s.re →
  HasSum (fun e => qe v f.n s e * c e * φ g) (LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (TruncatedTraceCharacter₂ v f.n R) φ s g)
def CoefficientSeriesRational : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) c φ, HasScalarZetaCoefficients v μ f c → InCuspidalClass f φ → ∃ (P Q : ℂ[X]) (σ : ℝ), Q ≠ 0 ∧ (P = 0 → c = 0) ∧
  (∀ α, α ≠ 0 → ¬ Ray v f α → Q.eval α⁻¹ ≠ 0) ∧ ∀ s : ℂ, σ < s.re → HasSum (fun e => Q.eval (qs v s) * (qe v f.n s e * c e)) (P.eval (qs v s))
def CoefficientsNotAllZero : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) c φ, HasScalarZetaCoefficients v μ f c → InCuspidalClass f φ → c ≠ 0
def OrdersUnique : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) o o' φ, InCuspidalClass f φ → HasRationalZetaIntegral v f o → HasRationalZetaIntegral v f o' → ∀ z ≠ 0, o z = o' z
def SeriesQuotientWithOrders : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) o c φ, InCuspidalClass f φ → HasRationalZetaIntegral v f o → HasScalarZetaCoefficients v μ f c → ∃ (P Q : ℂ[X]) (σ : ℝ), P ≠ 0 ∧ Q ≠ 0 ∧
  (∀ z ≠ 0, o z = (Q.rootMultiplicity z⁻¹ : ℤ) - P.rootMultiplicity z⁻¹) ∧ ∀ s : ℂ, σ < s.re → HasSum (fun e => Q.eval (qs v s) * (qe v f.n s e * c e)) (P.eval (qs v s))
def RationalFunctionPoleLocation : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) o, Eigen f → HasRationalZetaIntegral v f o → ∀ z ≠ 0, 0 < o z → Ray v f z

end GeneralLinearForms.LocalZetaFunction
