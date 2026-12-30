import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.GaloisTransport.MomentTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorTransport.SenOperatorTransport

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
open AbsoluteGrothendieck.SenOperatorFreeProP
variable (p : ℕ) [Fact p.Prime]

theorem e_main (hTH : SurfaceSenOperatorExists p) (hcharTransformInt : SurfaceCharacterTransformIntegral p) : SurfaceCyclotomicEquivariance p :=
  e_main_of p hTH (by
    intro H0 F _ _ ρ hc τ N Th hT
    exact AbsoluteGrothendieck.SenOperatorFreeProP.SenOperatorTransport₂.sen_operator_spec_conjugateEnd hc τ N Th hT) hcharTransformInt

end AbsoluteGrothendieck.SenOperatorClosedSurface.GaloisMomentTransport
