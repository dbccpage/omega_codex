import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.GaloisTransport.Equivariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.GaloisTransport.MomentTransport

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
open AbsoluteGrothendieck.SenOperatorFreeProP
variable (p : ℕ) [Fact p.Prime]

theorem e_main_atEveryPrime (hTH : SurfaceSenOperatorExistsAtEveryPrime p) (hcharTransformInt : SurfaceCharacterTransformIntegralAtEveryPrime p) : SurfaceCyclotomicEquivarianceAtEveryPrime p :=
  e_main_of_atEveryPrime p hTH (by
    intro H0 F _ _ ρ hc τ N Th hT
    exact AbsoluteGrothendieck.SenOperatorFreeProP.SenOperatorTransport₂.sen_operator_spec_conjugateEnd hc τ N Th hT) hcharTransformInt

end AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
