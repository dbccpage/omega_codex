import Gln.AutomorphicForms.UnramifiedPlaces.Tempered
import Gln.AutomorphicForms.UnramifiedPlaces.FromAlmostAllPrimes

open NumberField Filter

namespace UnramifiedPlaces
open GeneralLinearForms.SatakeSystemBackground

theorem temperedOffLevel : TemperedOffLevel := fun v pr out => tempered v pr out

theorem temperedAE (n : ℕ) : TemperedAlmostEverywhereInRank ℚ n := temperedAE_rat temperedOffLevel n

theorem tempered_of_induction {n : ℕ} {E : Type} [Field E] [NumberField E] (w : WeakInduction ℚ E) (f : FormsOfAllRanks.Statement.Eigenform n E) :
    ∀ᶠ v in cofinite, ∀ i, ‖f.α v i‖ = 1 :=
  eigenform_of_temperedAE (temperedAE_of_induction temperedOffLevel w) f

theorem ramanujan_weak (p : LiftsAndProducts) (w : AllWeakTransfers) (n : ℕ) : RamanujanBound.Statement.Ramanujan n :=
  ramanujan_of_weakTransfers temperedOffLevel p w n

theorem ramanujan (t : GeneralLinearForms.AdelicTransferComparison.Transfers) (n : ℕ) : RamanujanBound.Statement.Ramanujan n := ramanujan_of_transfers temperedOffLevel t n

end UnramifiedPlaces
