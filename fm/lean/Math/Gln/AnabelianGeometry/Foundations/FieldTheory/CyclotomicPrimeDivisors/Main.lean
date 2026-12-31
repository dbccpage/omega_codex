import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.CyclotomicPrimeDivisors.RootsFieldInfinitePrimes

namespace PadicSections
namespace G

theorem infinitelyManyPrimesDvdCardSubOne_holds : InfinitelyManyPrimesDvdCardSubOne := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR
  exact infinite_primes_dvd_card_rootsField_sub_one D.Om l hl hR.2.1.1

end G
end PadicSections
