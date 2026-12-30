import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.MatrixCoefficientIntegrals

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

def ClassFormIsLevelVector : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (f : Form k) φ (S : Finset (Pl k)) M, InCuspidalClass f φ → IsModulus₂ S M → Lev Set.univ M φ → (∀ u ∉ S, ∃ a, Sat u φ a) → ∃ g : Sys k, Vec S M g φ
def AuxiliaryTestIntegralValue : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) S T D M N a χ e (g : Sys k) (φ : G k n → ℂ) (σ₁ : ℝ), 0 < n → Aux v S T D M N a χ e → Vec S M g φ →
  ∃ ε b, Bump (k := k) (n := n) ε b ∧ ∃ s : ℂ, σ₁ < s.re ∧ ∫ y in CongruenceSetAt v n (pv v M.val), ThV v T (M * N) a b (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp ((s + (n - 1) / 2) * lnd y) ∂Measure.haar ≠ 0
def HaarSplitsAtOnePlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (t : v.adicCompletion k), t ≠ 0 → ‖t‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧ ∀ H : G k n → ℂ, Integrable H Measure.haar →
  ∫ y, H y ∂Measure.haar = c * ∫ y in CongruenceSetAt v n t, (∫ x, ex0 (fun z => H (y * finitePlaceEmbedding v z)) x * ((‖(of x).det‖ ^ n)⁻¹ : ℝ) ∂muM μ n n) ∂Measure.haar
def St_side : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) φ M, InCuspidalClass f φ → ‖pv v M.val‖ < 1 → IsSimpleVector v M φ → ∃ c : ℂ, c ≠ 0 ∧ ∀ (χ : (Ad k)ˣ →* ℂ) (ζ : ℂ) (Γ : G k f.n → ℂ) (w : ℂ), IsChar χ → IsUnramifiedWithValueAt χ v ζ →
  Measurable Γ → (∀ y x, Γ (y * finitePlaceEmbedding v x) = Γ y) → (f.n : ℝ) ≤ w.re → ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, IsCongruenceBiInvariant v (pv v M.val) Ψ →
  Integrable (fun y : G k f.n => Ψ (gv v y).val * Γ y * exp (w.re * lnd y)) Measure.haar →
  ∫ y, Ψ (gv v y).val * Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar =
    c * (∑' e : ℤ, ζ ^ e * qe v f.n (w - (f.n - 1) / 2) e * tc v μ Ψ φ e) * ∫ y in CongruenceSetAt v f.n (pv v M.val), Γ y * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
def LocalTransformsPreserveTestFunctions : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (t : v.adicCompletion k) (ρ : ℝ), Chr (fun x : v.adicCompletion k => psi (ev v x)) ρ → t ≠ 0 → ‖t‖ < 1 →
  (∀ Ψ ∈ TsF (v.adicCompletion k) n, LocalMatrixFourierTransform₂ v μ Ψ ∈ TsF (v.adicCompletion k) n ∧ ConjTransposeFourierTransform v μ Ψ ∈ TsF (v.adicCompletion k) n ∧ (IsCongruenceBiInvariant v t Ψ → IsCongruenceBiInvariant v t (ConjTransposeFourierTransform v μ Ψ))) ∧
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ (ConjTransposeFourierTransform v μ (fun x => if ‖x - of.symm 1‖ ≤ ‖t‖ then 1 else 0) = fun y => c₁ * TruncatedTraceCharacter₂ v n (ρ / ‖t‖) y) ∧
    ConjTransposeFourierTransform v μ (TruncatedTraceCharacter₂ v n (ρ / ‖t‖)) = fun y => if ‖y - of.symm 1‖ ≤ ‖t‖ then (c₂ : ℂ) else 0
def GlobalFunctionalEquationSimpleVector : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (f : Form k) φ (S₀ : Finset (Pl k)) (M : (Ad k)ˣ), InCuspidalClass f φ → IsModulus₂ S₀ M → Lev Set.univ M φ → ‖pv v M.val‖ < 1 → IsSimpleVector v M φ →
  ∃ (ζ : ℂ) (𝒜 ℬ : ℂ → ℂ) (σ : ℝ), ‖ζ‖ = 1 ∧ (∃ s₀ : ℂ, σ < s₀.re ∧ 𝒜 s₀ ≠ 0) ∧ ∀ Ψ ∈ TsF (v.adicCompletion k) f.n, IsCongruenceBiInvariant v (pv v M.val) Ψ → ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ ∀ s : ℂ, σ < s.re →
    Z s = (∑' e : ℤ, ζ ^ e * qe v f.n s e * tc v μ Ψ φ e) * 𝒜 s ∧ Z (1 - s) = conj (∑' e : ℤ, ζ ^ e * qe v f.n (conj s) e * tc v μ (ConjTransposeFourierTransform v μ Ψ) φ e) * ℬ s

end GeneralLinearForms.LocalZetaFunction
