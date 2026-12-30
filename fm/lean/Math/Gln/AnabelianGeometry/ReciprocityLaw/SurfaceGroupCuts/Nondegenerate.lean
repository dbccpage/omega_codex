import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Coinvariants
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.ContractionMain
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.CuspExponent
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Graphicity
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Local
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Rigidity
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingExists

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
variable (periodic : PeriodicOfDegenerate)
include periodic

theorem keptOfDegenerate : KeptOfDegenerate :=
  keptOfDegenerate_of periodic (localCut_of cuspsCyclotomic) (keptCut rigidity contraction)

theorem nondegenerateOfCurvePlace : NondegenerateOfCurvePlace :=
  nondegenerateOfCurvePlace_of periodic noPeriodicOdd

theorem nondegenerateOfCoinvariants : NondegenerateOfCoinvariants :=
  nondegenerateOfCoinvariants_of Weights.fillingsExist rigidity (keptOfDegenerate periodic)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
