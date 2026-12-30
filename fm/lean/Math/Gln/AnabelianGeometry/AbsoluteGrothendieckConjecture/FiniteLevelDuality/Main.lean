import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.UnitriangularCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Exactness.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Descent.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.ExteriorAlgebra.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Examples.KoszulNormElements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Theta.Theta
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.LatticeNorm.NormModP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.LatticeNorm.TrivialCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.GenusOneRelation.Main

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
variable (p : ℕ) [Fact p.Prime]

theorem finiteLevelPoincareDuality_holds₂ : FiniteLevelPoincareDuality p := finiteLevelPoincareDuality_holds p

theorem freeSystemCharactersExist_holds : FreeSystemCharactersExist p := freeSystemCharactersExist_holds₂ p

theorem koszulDivisibility_holds : KoszulDivisibility p :=
  koszulDivisibility_of_descent p (koszul_descent_of_exact_of_kernel_of_degree p (koszul_exact_in_positive_degree (p := p)) (koszul_kernel_degree_zero (p := p)) (koszulDifferential_raises_degree (p := p)))

theorem koszulNormProductInstance_holds₂ : KoszulNormProductInstance p := koszulNormProductInstance_holds p

theorem koszulCounterexample_holds₂ : KoszulDivisibilityFailsAtZeroScalar p := koszulCounterexample_holds p

theorem commutatorClosureDualityInstance_holds₂ : CommutatorPoincareDualityInstance p := commutatorClosureDualityInstance_holds (p := p)

theorem crossedLiftCharacterVanishing_holds : CrossedLiftCharacterVanishing p := th_Theta p

theorem automorphism_norm_maps_lattice_to_prime_smul : NormMapsLatticeIntoPrimeMultiple p := lattice_norm_mem_prime_smul (p := p)

end AbsoluteGrothendieck.DualityKoszulLatticeNorm
