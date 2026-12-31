import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Cusps.ConditionalLaw
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP

theorem proPLawWithCuspsAtEveryPrime : ProPLawWithCuspsAtEveryPrime :=
  haveI := Forms.Rigidity.riemannExistence
  Two.inputs.proPLawWithCuspsAtEveryPrime proPLawWithCusps

end MainClauses.AnabelianReciprocity.ProP
