import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IdeleOrders
import Gln.AutomorphicForms.GeneralLinear.Background.SatakeExponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.SatakeSystems
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

def SatakeSystemAnalyticProperties : Prop := satakeSystemTheory.Ok ∧ satakeSystemTheory.GrowthBounds ∧ (∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'],
  Module.finrank k k' = 2 → satakeSystemTheory.G5 k k') ∧ ∀ (k : Type) [Field k] [NumberField k], RiemannHypothesisCuspForms k → satakeSystemTheory.Deep k

end GeneralLinearForms.SatakeSystems
