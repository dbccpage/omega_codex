import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CharacterFamilies
import Gln.AutomorphicForms.GeneralLinear.CharacterExtension.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.ClosedFamilies
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

def ExistsClosedCountableFamily : Prop := ∀ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (A : Set (Sys F)), A.Countable → Θ.CuspClosureRules F → ProdOff Θ S →
  (∀ x ∈ A, Θ.Cusp S x) → ∃ C : ClosedCuspFamily Θ S, ∀ x ∈ A, ∃ X : C.B, EqOff S (C.sys X) x

end GeneralLinearForms.ClosedFamilies
