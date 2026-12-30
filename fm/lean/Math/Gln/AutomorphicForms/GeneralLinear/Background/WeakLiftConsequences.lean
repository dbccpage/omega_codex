import Gln.AutomorphicForms.GeneralLinear.Background.ExactWeakTransfers
import Gln.AutomorphicForms.GeneralLinear.Background.BoundsEveryFinitePlace

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.SatakeSystemBackground

def C6F (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] : Prop := ∀ f : Form k, ∃ S : RealIsobaricSum K, S.rank = f.n ∧ S.Unitary ∧
  ∀ (w : Pl K) a, Sat (w.under (𝓞 k)) f.φ a → S.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 k)))
def WeakLiftInductionConsequences : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K], WeakInduction k K → WeakBaseChange k K → C6F k K ∧ FieldsBelow.StF k K
def LastThm : Prop := LiftsAndProducts → AllWeakTransfers → (∀ (k : Type) [Field k] [NumberField k], WPr k ∧ FinitePlaceBoundOfAlmostEverywhere k ∧ (HalfIntegralExponents → TemperedOfAlmostEverywhereTempered k ∧ (ExponentsAdd → SinglePlaceTemperednessFacts k ∧
    ∀ (K : Type) [Field K] [NumberField K] [Algebra k K], C1 k K ∧ BaseChangeExists k K))) ∧
  (HalfIntegralExponents → ∀ (k₀ : Type) [Field k₀] [NumberField k₀], (∀ n, TemperedAlmostEverywhereInRank k₀ n) → ∀ (k : Type) [Field k] [NumberField k], (∀ f : Form k, f.Tempered) ∧ (ExponentsAdd → C2 k))

end GeneralLinearForms.SatakeSystemBackground
