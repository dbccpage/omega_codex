import Gln.AutomorphicForms.GeneralLinear.Background.FinitePlaceExponents
import Gln.AutomorphicForms.GeneralLinear.Background.HalfIntegralExponents
import Gln.AutomorphicForms.GeneralLinear.Background.FieldClasses

open NumberField IsDedekindDomain Filter RamanujanSelberg

namespace GeneralLinearForms.SatakeSystemBackground

def WPr (k : Type) [Field k] [NumberField k] : Prop := ∀ c d : Form k, Eigen c → Eigen d → ∃ W : RealIsobaricSum k, IsWeakProduct c d W
def TemperedOfAlmostEverywhereTempered (k : Type) [Field k] [NumberField k] : Prop := (∀ f : Form k, f.IsTemperedAtAlmostAllPlaces → f.Tempered) ∧ ∀ f : Form k, TemperedAlmostEverywhereInRank k f.n → f.Tempered

def LastEvI : Prop := LiftsAndProducts → HalfIntegralExponents → ∀ (k K : Type) [Field k] [NumberField k] [IsTotallyReal k] [Field K] [NumberField K] [Algebra k K], WPr K → WeakInduction k K →
  TemperedOfAlmostEverywhereTempered K ∧ ((∀ n, TemperedAlmostEverywhereInRank k n) → ∀ f : Form K, f.Tempered)
def LastEvA : Prop := LiftsAndProducts → HalfIntegralExponents → FieldsBelow.TransfersInClass (fun _ _ _ => True) → (∀ (K : Type) [Field K] [NumberField K], TemperedOfAlmostEverywhereTempered K) ∧
  ∀ (k : Type) [Field k] [NumberField k], (∀ n, TemperedAlmostEverywhereInRank k n) → ∀ (K : Type) [Field K] [NumberField K] (f : Form K), f.Tempered

end GeneralLinearForms.SatakeSystemBackground
