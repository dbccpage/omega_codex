import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Assembly02
import Gln.AnabelianGeometry.ProPReciprocityLaw.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP

theorem proPLawWithCusps : ProPLawWithCusps :=
  haveI := Forms.Rigidity.riemannExistence
  proPLawWithCusps_of AnabelianReciprocityLaw.DeRham.axSenTate HeightLimitLattices.coreGen Bound.periodBound
    (fun _ _ => Motives.globalMembersAreParts_holds) fun _ _ => Density.localDensity

end MainClauses.AnabelianReciprocity.ProP
