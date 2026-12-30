import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.General
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.RiemannExistence
import Gln.AnabelianGeometry.ProPReciprocityLaw.Assembly
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Background
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Conclusion

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP

theorem proPLaw : ProPLaw :=
  haveI := Forms.Rigidity.riemannExistence
  proPLaw_of AnabelianReciprocityLaw.DeRham.axSenTate HeightLimitLattices.coreGen Bound.periodBound
    (fun _ _ => Motives.globalMembersAreParts_holds) fun _ _ => Density.localDensity

end MainClauses.AnabelianReciprocity.ProP
