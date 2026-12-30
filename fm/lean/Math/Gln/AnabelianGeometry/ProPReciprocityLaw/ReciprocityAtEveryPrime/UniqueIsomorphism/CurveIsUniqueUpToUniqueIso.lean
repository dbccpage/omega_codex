import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannExistence
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.UniqueIsomorphism.UniquenessGivenRiemannExistence

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP

theorem curveIsUniqueUpToUniqueIso : CurveIsUniqueUpToUniqueIso :=
  haveI := Forms.Rigidity.riemannExistence
  curveIsUniqueUpToUniqueIso_of_riemann

end MainClauses.AnabelianReciprocity.ProP
