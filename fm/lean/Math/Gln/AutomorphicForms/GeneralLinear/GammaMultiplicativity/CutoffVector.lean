import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FinitePlaceLemmas
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction

def St_w0 : Prop := ∀ (k : Type) [Field k] [NumberField k] (u : Pl k) (n : ℕ) (c : k) (t₀ : u.adicCompletion k), ‖t₀‖ ≤ 1 → (∀ x : u.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c * ev u x) = 1) →
  ∃ w : GL (Fin n) (u.adicCompletion k) → ℂ, IsLocalWhittakerType u c w ∧ IsCongruenceRightInvariant u t₀ w ∧ w 1 = 1
def IndicatorMeanNeZero : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (u : Pl k) (m : ℕ) (A : Set (GL (Fin m) (u.adicCompletion k))) (t : u.adicCompletion k), t ≠ 0 → (∀ h, ∀ κ ∈ PrincipalCongruenceSubgroup₉ u m t, h * κ ∈ A ↔ h ∈ A) →
  (1 : GL (Fin m) (u.adicCompletion k)) ∈ A → mK u (fun h => if h ∈ A then 1 else 0) ≠ 0

end GeneralLinearForms.GammaMultiplicativity
