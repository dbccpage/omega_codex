import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GraphLayer
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GraphVertex
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalWeights

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham

theorem filtrationOfWeights : FiltrationOfWeights :=
  Graph.filtration_of_filled Graph.filledIsCurveRep Weights.localOfWeights

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
