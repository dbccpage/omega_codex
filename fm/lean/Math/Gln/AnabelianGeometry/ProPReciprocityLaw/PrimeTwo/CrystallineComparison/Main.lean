import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.FontaineComparison
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SmallDiscsOfSiegelSpace
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.PolarisationAndEndomorphisms

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open Two.Model
open SmallDisc (transportsAreNear_holds transportsAreRegular_holds)
open AnabelianReciprocityLaw.DeRham (AxSenTate)

variable (ι : ℂ ≃+* ℂ_[2])

theorem formalGroupHypotheses : FormalGroupHypotheses₂ ι :=
  ⟨modelsExist_holds ι, lawIsIntegral_holds ι, integralsAreCritical_holds ι, coordinatesAreBounded_holds ι,
    modelsHavePoints_holds ι, homsAreIntegral_holds ι, seriesAreCongruent_holds ι, conjugatesExist_holds ι,
    lawsAreConjugate_holds ι, inertiaRepresents_holds ι,
    nearbyModelsExist_of ι (transportsAreNear_holds ι) (transportsAreRegular_holds ι),
    inertiaActsTrivially_holds ι⟩

theorem compositesAreCrystalline : CompositesAreCrystalline ι :=
  compositesAreCrystalline_of (formalGroupHypotheses ι) (transportsAreNear_holds ι) (transportsAreRegular_holds ι)

theorem crystallineLaws : CrystallineLaws ι := crystallineLaws_of (formalGroupHypotheses ι)

theorem crystallineIsUnique (sen : AxSenTate 2) : CrystallineIsUnique ι :=
  crystallineIsUnique_of (formalGroupHypotheses ι) Tate.tateRespectsStructure sen

theorem crystallineCompares (sen : AxSenTate 2) : CrystallineCompares ι :=
  crystallineCompares_of (formalGroupHypotheses ι) Tate.tateRespectsStructure sen

end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
