import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.AnalyticProperties
import Gln.AutomorphicForms.GeneralLinear.Background.RamanujanUnramified
import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CharacterFamilies

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.SatakeSystems
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

def WeakLiftsOfSatakeSystems : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'], WeakBaseChange k k' → WeakQuadraticLift (k := k) k' satakeSystemTheory
def ProductsAndWeakLiftsTransfer : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ S : Finset (Pl F), ProductsExactOff S → ProdOff satakeSystemTheory S) ∧
  (WeakBaseChangeThreeQuadraticSteps F → LiftingHypotheses₂ satakeSystemTheory F ∧ ∀ τ : PrimeOrderCharacters.Tower8 F, WeakQuadraticLift (k := τ.K4) τ.K8 satakeSystemTheory)

end GeneralLinearForms.SatakeSystems
