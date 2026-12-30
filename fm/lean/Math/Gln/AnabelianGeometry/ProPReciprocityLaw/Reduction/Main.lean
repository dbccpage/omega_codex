import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Assembly
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Invariance
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Functoriality
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.PeriodLattice

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction

theorem toricQuotient : ToricQuotient :=
  toricQuotient_of parallelogram invariance (functoriality_of parallelogram) periodLattice

theorem goodReductionCriterion : GoodReductionCriterion := goodReductionCriterion_of toricQuotient

theorem goodReductionOfQuotient : GoodReductionOfQuotient :=
  goodReductionOfQuotient_of parallelogram invariance (functoriality_of parallelogram)

end MainClauses.AnabelianReciprocity.ProP.Reduction
