import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SmallDiscFromDyadicFamilies
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.NormalisedTower.DyadicPeriodBound
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.NormalisedTower.Specialisations

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

theorem oneDiscBound_holds (ι : ℂ ≃+* ℂ_[2]) : OneDiscBound ι :=
  oneDiscBound_of_dyadic ι dyadicPeriodBound dyadicSpecialisations

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
