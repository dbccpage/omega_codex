import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Parts
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction

theorem partsHaveGoodReduction : PartsHaveGoodReduction :=
  partsHaveGoodReduction_of goodReductionCriterion Family.Varieties.torsionIsAlgebraic

end MainClauses.AnabelianReciprocity.ProP.Reduction
