import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Defs

open NumberField Complex RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors

variable (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K]
def St_invariant : Prop := ∀ (v : Pl K) (L : Place v) m (A : GLv v m → ℂ) (g : GLv v m), GammaMultiplicativity.SmN v A → Summable (cell L.μ L.ϖ fun h => (‖A h‖ : ℂ)) →
  HasSum (cell L.μ L.ϖ fun h => A (h * g)) (∑' l, cell L.μ L.ϖ A l)
def St_rootsUnique : Prop := Degrees K → ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p) v F F' β β', PlaceOf t v → (∀ g ∈ CompletionLanglandsSubgroup t, F g = F' g) → HasArtinLFactor t v F β → HasArtinLFactor t v F' β' → β = β'
def St_injective : Prop := Premises K → Degrees K → ∀ R : Family, IsRec R → LiftsRec K R → Injectivity K R

end GeneralLinearForms.Pairs
