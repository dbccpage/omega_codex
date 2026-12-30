import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement

open NumberField RamanujanSelberg

namespace GeneralLinearForms.Main
open GeneralLinearForms.SatakeSystemBackground

def EveryPlaceOfFunctorialityAndTransfers : Prop := RamanujanSelberg.TotallyRealFunctorialityTheorem → AllWeakTransfers → Laplace ∧ ∀ (k : Type) [Field k] [NumberField k], Everywhere k ∧ SelbergClass ℚ k ∧ (RiemannHypothesisCuspForms ℚ → RiemannHypothesisCuspForms k ∧ RiemannHypothesisForPairs₂ k) ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra k K], C1 k K ∧ BaseChangeExists k K

end GeneralLinearForms.Main
