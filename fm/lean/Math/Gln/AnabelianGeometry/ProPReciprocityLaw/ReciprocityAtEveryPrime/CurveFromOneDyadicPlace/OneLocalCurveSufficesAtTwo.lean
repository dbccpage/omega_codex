import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.CurveFromOneDyadicPlace.CurveFromLocalBigMonodromy
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ConditionalLawAtEveryPrime

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic

theorem curveOfLocalCurve_of_periodBound [Forms.Rigidity.RiemannExistence] (H : Two.Inputs) (parts : WeilMembersAreParts 2) :
    CurveOfLocalCurve 2 :=
  Seeds.Place.nonempty_ringEquiv.elim fun ι => curveOfLocalCurve_of_localBigMonodromy
    (Two.Count.localMapsAreGlobalAtTwo H.hilbert H.mumfordTate (Two.smallDiscFacts H.tate (H.bound ι)))
    (Two.Tate.curveMembersAreParts 2) parts H.levelsHaveBigMonodromy

end MainClauses.AnabelianReciprocity.ProP.Dyadic
