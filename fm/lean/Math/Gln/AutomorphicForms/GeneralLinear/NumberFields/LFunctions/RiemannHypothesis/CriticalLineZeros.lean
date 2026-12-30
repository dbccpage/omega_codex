import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CompletionZeros
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Theorem
import Gln.GaussianModel.AllRanks.Main

namespace GeneralLinearForms.Link
open RamanujanSelberg LanglandsGroupStatements

theorem line : Main.Everywhere ℚ →
    ∀ (K : Type) [Field K] [NumberField K], Main.Everywhere K → C1 ℚ K → Standard K ∧ (Lifts K → Grand K) :=
  joinLine FormsOfAllRanks.Main.riemannHypothesis FormsOfAllRanks.Main.rankOne

theorem lineAll : RamanujanSelberg.TotallyRealFunctorialityTheorem → SatakeSystemBackground.AllWeakTransfers → ∀ (K : Type) [Field K] [NumberField K], Standard K :=
  joinLineAll FormsOfAllRanks.Main.riemannHypothesis FormsOfAllRanks.Main.rankOne

theorem lineTransfers : SatakeSystemBackground.LiftsAndProducts → SatakeSystemBackground.AllWeakTransfers → ∀ (K : Type) [Field K] [NumberField K], Standard K ∧ (Lifts K → Grand K) :=
  fun p w K _ _ =>
    have h := (GeneralLinearForms.main.2.2.2.1 p w).2
    line (h ℚ).1 K (h K).1 ((h ℚ).2.2.2 K).1

end GeneralLinearForms.Link
