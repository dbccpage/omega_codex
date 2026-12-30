import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.LocalFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.ClassAdmissibility.ClassInnerProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

def St_mod : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (M₁ M₂ : (Ad k)ˣ), ∃ (S' : Finset (Pl k)) (M : (Ad k)ˣ), S ⊆ S' ∧ IsModulus₂ S' M ∧ (∀ u, ‖pv u M.val‖ ≤ ‖pv u M₁.val‖ ∧ ‖pv u M.val‖ ≤ ‖pv u M₂.val‖) ∧ ∀ u ∈ S, ‖pv u M.val‖ < 1
def ModulusWithGivenComponent : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (t : v.adicCompletion k), t ≠ 0 → ‖t‖ ≤ 1 → ∃ M : (Ad k)ˣ, IsModulus₂ {v} M ∧ pv v M.val = t
def CongruenceIndicatorIsTestFunction : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (t : v.adicCompletion k), t ≠ 0 → ‖t‖ < 1 → (fun x : Mx n (v.adicCompletion k) => if ‖x - of.symm 1‖ ≤ ‖t‖ then (1 : ℂ) else 0) ∈ TsF (v.adicCompletion k) n ∧
  IsCongruenceBiInvariant v t (fun x : Mx n (v.adicCompletion k) => if ‖x - of.symm 1‖ ≤ ‖t‖ then (1 : ℂ) else 0) ∧ ∃ V : ℝ, 0 < V ∧ ∀ (H : Type) [Group H] (j : GL (Fin n) (v.adicCompletion k) →* H) (Φ : H → ℂ), HasLevelAlong v j t Φ → ∀ (e : ℤ) g,
    LocalMatrixIntegral μ j (restrictToDetValuation e fun x : Mx n (v.adicCompletion k) => if ‖x - of.symm 1‖ ≤ ‖t‖ then (1 : ℂ) else 0) Φ g = if e = 0 then V * Φ g else 0
def St_bit : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ), ∀ Ψ ∈ TsF (v.adicCompletion k) n, ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ < 1 ∧ ∀ t' : v.adicCompletion k, ‖t'‖ ≤ ‖t‖ → IsCongruenceBiInvariant v t' Ψ
def St_shift : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (t : ℤ → ℂ) (P Q : ℂ[X]) (ζ : ℂ), Rep v n t P Q → ‖ζ‖ = 1 → ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Q.eval (ζ * qs v s) ≠ 0 ∧ Q.eval (ζ * conj (qs v s)) ≠ 0 ∧
  ∑' e : ℤ, ζ ^ e * qe v n s e * t e = P.eval (ζ * qs v s) / Q.eval (ζ * qs v s) ∧ ∑' e : ℤ, ζ ^ e * qe v n (conj s) e * t e = P.eval (ζ * conj (qs v s)) / Q.eval (ζ * conj (qs v s))
def TranslatesPreserveClass : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (f : Form k) φ ψ M, InCuspidalClass f φ → Lev Set.univ M φ → IsSimpleVector v M φ → ψ ∈ LevelPartOfTranslateSpan v M φ → ψ ≠ 0 → InCuspidalClass f ψ ∧ Lev Set.univ M ψ ∧ IsSimpleVector v M ψ ∧ LevelPartOfTranslateSpan v M ψ = LevelPartOfTranslateSpan v M φ

end GeneralLinearForms.LocalZetaFunction
