import Gln.AbelianVarieties.ThetaFunctions.Reduction.AbelianVarietyDefs
import Gln.AbelianVarieties.ThetaFunctions.Computability.Primes
import Gln.AbelianVarieties.ThetaFunctions.Reduction.ValuativeLift

namespace Five

open NumberField
section
variable {F : Fld} [NumberField F] {l : ℕ} [Fact l.Prime]

theorem inertAbove_mono {m m' : ℕ} {g : RingAut Qb} (h : InertAbove m' g) (hm : m ≤ m') :
    InertAbove m g :=
  have ⟨p, hp, e, h1, h2⟩ := h
  ⟨p, hp, e, hm.trans_lt h1, h2⟩

end

end Five
