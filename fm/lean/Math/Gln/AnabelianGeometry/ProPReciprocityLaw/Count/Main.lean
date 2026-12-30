import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Assembly
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Periods.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Prime.Parts

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count

theorem localMapsAreGlobal {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} (hp : p ≠ 2)
    (inputs : Periods.Inputs ι) (core : MumfordTateTateForms.CoreGen) : LocalMapsAreGlobal ι :=
  localMapsAreGlobal_of_periods hp (algebraicPeriods_of inputs hp) (transcendentalPeriods_of inputs hp)
    (Prime.independentOfPrime_of_core Family.Varieties.tateFacts core)

end MainClauses.AnabelianReciprocity.ProP.Count
