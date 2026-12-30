import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.AlgebraicCentres.Existence
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SiegelChart.SeparatingChart
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.OverconvergentModelIsDyadic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SmallDiscsOfSiegelSpace
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.OneDisc.BoundNearOneVariety
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Rescaling.OverconvergentModelExists
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

variable (ι : ℂ ≃+* ℂ_[2])

theorem goodReductionIsOpenAtTwo_in_thetaNull : GoodReductionIsOpenAtTwo ι := fun g Ω hg hΩ good => by
  obtain ⟨ε, pos, isOpen⟩ := Two.Model.goodReductionIsOpenAtTwo_along_small_gaussManinTransports ι (transportsAreNear_holds ι)
    (transportsAreRegular_holds ι) g Ω hg hΩ good
  obtain ⟨δ, pos, transport⟩ := transportsExist_holds ι g Ω hg hΩ ε pos
  exact ⟨δ, pos, fun Ω' c h near => (transport Ω' c h near).elim (isOpen Ω')⟩

theorem modelExists_at_two : ModelExists ι :=
  modelExists_of ι derivativesAreBounded (separatingChartExists ι) (smallDiscsExist_holds ι)
    (goodReductionIsOpenAtTwo_in_thetaNull ι) (Two.Model.tateModulesAreUnramified_holds ι)

theorem oneDiscBound_of_dyadic (bound : DyadicPeriodBound) (specialise : DyadicSpecialisations) :
    OneDiscBound ι :=
  oneDiscBound_of ι bound specialise ProP.Bound.existsApproximation Seeds.seed (modelExists_at_two ι)
    (modelsAreDyadic ι) (smallDiscsExist_holds ι) (centresExist_of ι (smallDiscsExist_holds ι))
    (transportsInChart_holds ι) framesInChart

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
