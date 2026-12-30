import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SymmetricPart
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

theorem deriv_degreeRaising_symmPart (p : ℕ) [Fact p.Prime] : derivDegreeRaisingSymmPart p :=
  deriv_symmPart_of_tensor_sum (deriv_lengthTwo_block_eq_tensor_sum p)

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
