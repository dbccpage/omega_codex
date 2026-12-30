import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannExistence
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Examples
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.DivisibilityOfJacobians
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.ConditionalCurveFromFillings

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic

theorem puncturedCurveOfCurveFillings_at_every_prime (p : ℕ) [Fact p.Prime] : PuncturedCurveOfCurveFillings p :=
  haveI := Forms.Rigidity.riemannExistence
  Gluing.puncturedCurveOfCurveFillings_of_jacobiansAreDivisible (fun _ _ => AnabelianReciprocityLaw.exists_model_of_type) Gluing.jacobiansAreDivisible

end MainClauses.AnabelianReciprocity.ProP.Dyadic
