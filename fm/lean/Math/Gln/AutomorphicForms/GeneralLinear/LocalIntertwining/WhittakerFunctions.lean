import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.LocalPairSeries
import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.IntertwiningOperator

open NumberField IsDedekindDomain RamanujanSelberg MeasureTheory Matrix

noncomputable section
namespace GeneralLinearForms.LocalIntertwining
open GeneralLinearForms.SatakeSystemBackground

def St_m1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k), ∃ μ : Measure (v.adicCompletion k), μ.IsAddHaarMeasure ∧ M1 v μ
def LocalWhittakerFunctionProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (L : List ℂ) (t : (v.adicCompletion k)) (F : GL (Fin n) (v.adicCompletion k) → ℂ), c ≠ 0 → t ≠ 0 → IsInducedOfLevel v L t F →
  (∀ g, LocalZetaFunction.IsLam v c (fun x => F (x * g)) (PrincipalSeriesWhittakerFunction v c F g)) ∧ GammaMultiplicativity.IsLocalWhittakerType v c (PrincipalSeriesWhittakerFunction v c F) ∧ GammaMultiplicativity.IsCongruenceRightInvariant v t (PrincipalSeriesWhittakerFunction v c F) ∧ Continuous F ∧
  (∀ x : GL (Fin n) (v.adicCompletion k), (∃ t' : (v.adicCompletion k), t' ≠ 0 ∧ ‖t'‖ ≤ ‖t‖ ∧ IsInducedOfLevel v L t' fun g : GL (Fin n) (v.adicCompletion k) => F (g * x)) ∧ ∀ g, PrincipalSeriesWhittakerFunction v c (fun y => F (y * x)) g = PrincipalSeriesWhittakerFunction v c F (g * x)) ∧
  (∀ F' (z : ℂ), IsInducedOfLevel v L t F' → IsInducedOfLevel v L t (z • F + F') ∧ PrincipalSeriesWhittakerFunction v c (z • F + F') = z • PrincipalSeriesWhittakerFunction v c F + PrincipalSeriesWhittakerFunction v c F') ∧
  ∀ μ : GL (Fin n) (v.adicCompletion k) →₀ ℂ, (∃ t' : (v.adicCompletion k), t' ≠ 0 ∧ ‖t'‖ ≤ ‖t‖ ∧ IsInducedOfLevel v L t' (WhittakerRays.act μ F)) ∧ PrincipalSeriesWhittakerFunction v c (WhittakerRays.act μ F) = WhittakerRays.act μ (PrincipalSeriesWhittakerFunction v c F)
def FamilyWhittakerIsLaurentPolynomial : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (c : k) (t : (v.adicCompletion k)) (f : (Fin n → ℂ) → GL (Fin n) (v.adicCompletion k) → ℂ), c ≠ 0 → t ≠ 0 → IsLaurentInducedFamily v t f → ∀ g, GammaMultiplicativity.LPf fun β => PrincipalSeriesWhittakerFunction v c (f β) g

end GeneralLinearForms.LocalIntertwining
