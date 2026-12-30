import Gln.AnabelianGeometry.ProPReciprocityLaw.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ConditionalLawAtEveryPrime
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.HilbertIrreducibility.DenseSpecialisations
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.TwistedHomologyInAbelianVarieties

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP

theorem Two.inputs : Two.Inputs where
  tate := AnabelianReciprocityLaw.DeRham.axSenTate 2
  mumfordTate := HeightLimitLattices.coreGen
  hilbert := Two.Count.Hilbert.hilbertIrreducibility
  bound := Two.SmallDisc.oneDiscBound_holds
  fontaineMazur := Two.Tate.globalMembersAreParts_holds 2

theorem proPLawAtEveryPrime : ProPLawAtEveryPrime :=
  haveI := Forms.Rigidity.riemannExistence
  Two.inputs.proPLawAtEveryPrime proPLaw

end MainClauses.AnabelianReciprocity.ProP
