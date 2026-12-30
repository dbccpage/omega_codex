import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Derivatives.BoundedDenominators
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.SmallDiscsExist
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SmallTransports.ExistenceUniqueness
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ThetaGerms.AlgebraicHomomorphisms

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

variable (ι : ℂ ≃+* ℂ_[2])

theorem smallDiscsExist_holds : SmallDiscsExist ι := smallDiscsExist_of ι derivativesAreBounded

theorem jetsAreBounded_holds : JetsAreBounded ι := jetsAreBounded (ι := ι) derivativesAreBounded

theorem jetsConverge_holds : Hecke.JetsConverge ι := jetsConverge_of (ι := ι) (jetsAreBounded_holds ι)

theorem transportsAreNear_holds : TransportsAreNear ι := transportsAreNear (ι := ι) (jetsAreBounded_holds ι)

theorem transportsInChart_holds : TransportsInChart ι :=
  transportsInChart_of (smallDiscsExist_holds ι) (jetsAreBounded_holds ι)

theorem transportsExist_holds : TransportsExist ι :=
  transportsExist_of (smallDiscsExist_holds ι) (jetsAreBounded_holds ι)

theorem transportsAreRegular_holds : TransportsAreRegular ι :=
  transportsAreRegular_of (smallDiscsExist_holds ι) (jetsAreBounded_holds ι)

theorem transportsAreDetermined_holds : Hecke.TransportsAreDetermined ι :=
  transportsAreDetermined_of (smallDiscsExist_holds ι) (jetsAreBounded_holds ι)

theorem transcendentalPointsExist_holds : TranscendentalPointsExist ι :=
  transcendentalPointsExist_of (smallDiscsExist_holds ι) (jetsAreBounded_holds ι)

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
