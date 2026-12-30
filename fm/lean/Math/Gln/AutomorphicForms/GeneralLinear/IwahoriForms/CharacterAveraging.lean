import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TrivialCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.IwahoriForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.LocalZetaFunction

def ExistsCharacterAveragingFamily : Prop := ∀ (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) t ξ (x : G k n → ℂ) (t' : v.adicCompletion k), IsUnitaryCharactersOfLevel v t ξ → t' ≠ 0 → HasLevelAlong v (finitePlaceEmbedding v) t' x →
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (τ : ι → GL (Fin n) (v.adicCompletion k)) (d : ι → Fin n → (v.adicCompletion k)ˣ),
    (∀ c, τ c ∈ KO v n ∧ (∀ a, (τ c).val a a = d c a ∧ ‖(d c a).val‖ = 1) ∧ ∀ a b, b < a → ‖(τ c).val a b‖ ≤ ‖t‖) ∧
    IwX v t ξ fun g => ∑ c, conj ((∏ a : Fin n, ξ a (d c a) : ℂˣ) : ℂ) * x (g * finitePlaceEmbedding v (τ c))

end GeneralLinearForms.IwahoriForms
