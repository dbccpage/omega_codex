import Gln.GaussianModel.FiniteCovers.MainTheoremPart01
import Gln.GaussianModel.FiniteCovers.Algebraicity.Main
import Gln.GaussianModel.FiniteCovers.CuspForms.AllPrimes.Main
import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.Main

namespace FiniteCoverTheory.Main
open Statement

theorem components : Covers.Components := Join.components

theorem artin : Covers.Artin := Join.artin

theorem artin_representations : ArtinRepresentations := Join.artinRepresentations no_legs artin

theorem artin_at_every_prime : ArtinAtEveryPrime := Forms.AllPrimesCuspForms.artinAtEveryPrime artin_representations

theorem finite_at_every_prime : FiniteAtEveryPrime := Forms.AllPrimesCuspForms.finiteAtEveryPrime artin_representations

theorem six_sizes : SixSizes := Forms.AllPrimesCuspForms.sixSizes artin_representations

theorem maass_forms : MaassForms := Rational.maassForms artin_at_every_prime

end FiniteCoverTheory.Main
