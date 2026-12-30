import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ZetaIntegralIwasawa

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation

def St_res : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k), Finite (𝓞 k ⧸ v.asIdeal) ∧ (∀ o : 𝓞 k, ‖algebraMap (𝓞 k) (v.adicCompletion k) o‖ ≤ 1) ∧
  (∀ x : v.adicCompletion k, ‖x‖ ≤ 1 → ∃ o : 𝓞 k ⧸ v.asIdeal, ‖x - algebraMap (𝓞 k) (v.adicCompletion k) o.out‖ < 1) ∧
  (∀ o o' : 𝓞 k ⧸ v.asIdeal, ‖algebraMap (𝓞 k) (v.adicCompletion k) o.out - algebraMap (𝓞 k) (v.adicCompletion k) o'.out‖ < 1 → o = o') ∧ ∀ (ϖ : (v.adicCompletion k)ˣ) (x : v.adicCompletion k), Unif v ϖ → ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ.val‖

end GeneralLinearForms.IwahoriForms
