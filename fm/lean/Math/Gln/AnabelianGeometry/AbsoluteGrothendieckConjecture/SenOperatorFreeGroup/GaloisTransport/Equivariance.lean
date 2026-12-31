import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.GaloisTransport.MomentTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorTransport.SenOperatorTransport

namespace AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport
open AbsoluteGrothendieck.SenOperatorFreeProP
variable (p : ℕ) [Fact p.Prime]

theorem e_main (hTH : TH_Cut p) (hcharTransformInt : CharacterTransformIntegral p) : E_Cut p :=
  e_main_of p hTH (by
    intro H0 F _ _ ρ hc τ N Th hT
    exact AbsoluteGrothendieck.SenOperatorFreeProP.SenOperatorTransport₂.sen_operator_spec_conjugateEnd hc τ N Th hT) hcharTransformInt

end AbsoluteGrothendieck.SenOperatorFreeProP.GaloisTransport
