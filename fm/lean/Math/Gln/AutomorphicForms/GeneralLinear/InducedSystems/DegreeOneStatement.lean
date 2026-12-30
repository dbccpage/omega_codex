import Gln.AutomorphicForms.GeneralLinear.HighlyRamifiedCharacters.Statement
import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CharacterFamilies
import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents
import Gln.AutomorphicForms.GeneralLinear.Group01.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise Topology

noncomputable section
namespace GeneralLinearForms.DegreeOneExtensions
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

def St_iso : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], Module.finrank k K = 1 → ∀ (S : Finset (Pl k)) (S' : Finset (Pl K)) (a : Sys k), Over S S' →
  (satakeSystemTheory.Cusp S a ↔ satakeSystemTheory.Cusp S' (res K a))

end GeneralLinearForms.DegreeOneExtensions
