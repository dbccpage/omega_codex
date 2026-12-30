import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.IntegralCoordinates
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Immersion
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.PeriodFrames.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Expansion.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.FormalGroupLaw.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Homomorphisms.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Conjugates.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.NearbyVarieties.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.NearbyVarieties.UnramifiedTateModules
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.ConjugatesAndProducts

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Model

variable (ι : ℂ ≃+* ℂ_[2])

theorem hasCoordinates_of_goodReduction : CoordinatesExist ι := coordinatesExist_of ι lefschetzImmersionAtOrigin

theorem modelsHaveSeries_holds : ModelsHaveSeries ι := modelsHaveSeries (hasCoordinates_of_goodReduction ι)

theorem parametersGiveModels_holds : ParametersGiveModels ι :=
  Frames.parametersGiveModels lefschetzImmersionAtOrigin (hasCoordinates_of_goodReduction ι)

theorem modelsExist_holds : ModelsExist ι := Frames.modelsExist lefschetzImmersionAtOrigin (hasCoordinates_of_goodReduction ι)

theorem lawIsIntegral_holds : LawIsIntegral ι :=
  Law.lawIsIntegral (hasCoordinates_of_goodReduction ι) (modelsHaveSeries_holds ι)
    (Conjugates.jetsAreRational (hasCoordinates_of_goodReduction ι))

theorem integralsAreCritical_holds : IntegralsAreCritical ι := Frames.integralsAreCritical ι

theorem coordinatesAreBounded_holds : CoordinatesAreBounded ι := coordinatesAreBounded (hasCoordinates_of_goodReduction ι)

theorem modelsHavePoints_holds : ModelsHavePoints ι :=
  Law.modelsHavePoints (hasCoordinates_of_goodReduction ι) (modelsHaveSeries_holds ι)

theorem homsAreIntegral_holds : HomsAreIntegral ι :=
  have H := hasCoordinates_of_goodReduction ι
  homsAreIntegral H (modelsHaveSeries H) (Frames.generatorsAreAlgebraic H) (Conjugates.jetsAreRational H)

theorem seriesAreCongruent_holds : SeriesAreCongruent ι := seriesAreCongruent (hasCoordinates_of_goodReduction ι)

theorem conjugatesExist_holds : ConjugatesExist ι :=
  Conjugates.conjugatesExist (hasCoordinates_of_goodReduction ι) (parametersGiveModels_holds ι)
    (goodReductionOfConjugate _ norm_three_eq_one)

theorem lawsAreConjugate_holds : LawsAreConjugate ι := Conjugates.lawsAreConjugate (hasCoordinates_of_goodReduction ι)

theorem inertiaRepresents_holds : InertiaRepresents ι :=
  Conjugates.inertiaRepresents (hasCoordinates_of_goodReduction ι) (congruencesRepresent (hasCoordinates_of_goodReduction ι))

theorem oddPointsAreApart_holds : OddPointsAreApart ι :=
  Nearby.oddPointsAreApart (hasCoordinates_of_goodReduction ι) (modelsExist_holds ι) (lawIsIntegral_holds ι)
    (modelsHavePoints_holds ι) (modelsHaveSeries_holds ι)

theorem inertiaActsTrivially_holds : InertiaActsTrivially ι :=
  Nearby.inertiaActsTrivially (hasCoordinates_of_goodReduction ι) (Frames.generatorsAreAlgebraic (hasCoordinates_of_goodReduction ι))
    (modelsExist_holds ι) (lawIsIntegral_holds ι) (modelsHavePoints_holds ι) (modelsHaveSeries_holds ι)

theorem tateModulesAreUnramified_holds : TateModulesAreUnramified ι :=
  Nearby.tateModulesAreUnramified (inertiaActsTrivially_holds ι)

variable (near : TransportsAreNear ι) (regular : TransportsAreRegular ι)
include near regular

theorem goodReductionIsOpenAtTwo_along_small_gaussManinTransports : GoodReductionIsOpenAtTwo ι := Nearby.goodReductionIsOpenAtTwo_of_transportsAreNear_of_regular near regular

theorem nearbyModelsExist_of : NearbyModelsExist ι :=
  Nearby.nearbyModelsExist near regular formsAreBasis (hasCoordinates_of_goodReduction ι) (parametersGiveModels_holds ι)
    (congruencesRepresent (hasCoordinates_of_goodReduction ι))

end MainClauses.AnabelianReciprocity.ProP.Two.Model
