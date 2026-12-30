import Gln.AutomorphicForms.GeneralLinear.Background.SelbergClass

open NumberField RamanujanSelberg

namespace GeneralLinearForms.SatakeSystemBackground

def ExponentsAddAndHalfIntegral : Prop := ExponentsAdd ∧ (LiftsAndProducts → PrimeInduction → PrimeBaseChange → HalfIntegralExponents)
def LastR3 : Prop := LiftsAndProducts → PrimeInduction → PrimeBaseChange → ∀ (k : Type) [Field k] [NumberField k], Reach k → SinglePlaceTemperednessFacts k ∧ FinitePlaceBoundOfAlmostEverywhere k ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra k K] [IsGalois k K], Group.IsSolvable Gal(K/k) → C1 k K ∧ BaseChangeExists k K
def LastW2 : Prop := LiftsAndProducts → AllWeakTransfers → (∀ (k : Type) [Field k] [NumberField k], SinglePlaceTemperednessFacts k ∧ FinitePlaceBoundOfAlmostEverywhere k ∧ ProductLFunctionInSelbergClass ℚ k ∧ ∀ (K : Type) [Field K] [NumberField K] [Algebra k K], C1 k K ∧ BaseChangeExists k K) ∧
  ∀ (k₀ : Type) [Field k₀] [NumberField k₀], (∀ n, TemperedAlmostEverywhereInRank k₀ n) → ∀ (k : Type) [Field k] [NumberField k], (∀ f : Form k, f.Tempered) ∧ C2 k

end GeneralLinearForms.SatakeSystemBackground
