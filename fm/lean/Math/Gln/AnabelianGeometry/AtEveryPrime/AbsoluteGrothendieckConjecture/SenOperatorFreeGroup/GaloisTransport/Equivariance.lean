import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.GaloisTransport.Equivariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.GaloisTransport.MomentTransport

namespace AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport
open AbsoluteGrothendieck.SenOperatorFreeProP
variable (p : ℕ) [Fact p.Prime]

theorem e_main_atEveryPrime (hTH : TH_Cut_atEveryPrime p) (hcharTransformInt : CharacterTransformIntegralAtEveryPrime p) : E_Cut_atEveryPrime p :=
  e_main_of_atEveryPrime p hTH (by
    intro H0 F _ _ ρ hc τ N Th hT
    exact AbsoluteGrothendieck.SenOperatorFreeProP.SenOperatorTransport₂.sen_operator_spec_conjugateEnd hc τ N Th hT) hcharTransformInt

end AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport
