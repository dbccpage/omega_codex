import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IntegralShift
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CohomologyOccurrence.FixedDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CohomologyOccurrence.RegularWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GLnCohomology.EveryShift
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GLnCohomology.Purity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GLnCohomology.HalfIntegralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IntegralShift.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GLnCohomology.IsotypicSpace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GLnCohomology.SphericalVector
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GLnCohomology.UnramifiedSatake
import Gln.ArtinConjecture.GaloisFields.NumberFields.FieldChains.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.ParametersAllPlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.EigenclassExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.IsobaricParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.Existence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.InductiveStep
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.TopCase
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.CuspidalNotSum
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.Burnside.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Irreducibility
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GLnCohomology.SphericalLine
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GLnCohomology.LocalComponents
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.CochainOperators.Existence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Wigner
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LatticeDatum.TotallyComplexExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.TotallyComplexField
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Weight
import Gln.ArtinConjecture.GaloisFields.RealGroups.LocalParameters.ArchimedeanPlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.VectorExistence
import Gln.ArtinConjecture.GaloisFields.Assembly.ZetaTower.Step
set_option autoImplicit false
open NumberField
namespace ArtinGaloisProofs.CohomologyOccurrenceReduction
open ArtinGalois.ZCoh ArtinGalois.GLnCohomologyOccurrence

theorem inGt : ArtinGalois.ArchimedeanStandardDatum.InGt := ⟨ArtinGalois.RCt.hWD_holds, ArtinGalois.ArchimedeanStandardDatum.gNEx_holds, ArtinGalois.ArchimedeanStandardDatum.cuspN_holds, ArtinGalois.ArchimedeanStandardDatum.cohN_holds,
  ArtinGalois.ArchimedeanStandardDatum.wtN_holds, ArtinGalois.ArchimedeanStandardDatum.archN_holds, ArtinGalois.ArchimedeanStandardDatum.vecN_holds, ArtinGalois.ArchimedeanStandardDatum.zStep_holds⟩

theorem a2i : ArtinGalois.RCt.A2i := ArtinGalois.ArchimedeanStandardDatum.parabolicStepImplication_holds₄ inGt

theorem occurrence_reduction_hypotheses : ArtinGalois.RCt.A2o ∧ ArtinGalois.RCt.FrN :=
  ArtinGalois.ArchimedeanStandardDatum.isobaric_parameters_holds ArtinGalois.RCt.hWD_holds ArtinGalois.CuspidalCohomologyInputs.sphEx2_holds ArtinGalois.RCt.step_holds
    (ArtinGalois.ArchimedeanStandardDatum.topOfOf_holds inGt ArtinGalois.ArchimedeanStandardDatum.wignerLemmaHarmonicForms_holds ArtinGalois.ArchimedeanStandardDatum.psiN_holds)

theorem regAlgConjugateOver_of_core (hC : Core2All) (L : NumberFieldOddRank) [IsTotallyComplex L.K] : UntwistedCohomologyOver L :=
  isotypicSpaceOfSphericalLine_holds hC sphLineAll_holds locExAll_holds heckeOperatorExistsAll_holds ArtinGalois.CuspidalOccurrence.locIrr_holds ArtinGalois.CuspidalOccurrence.burnsideSubalgebraEqTop_holds L
    occurrence_reduction_hypotheses.1 occurrence_reduction_hypotheses.2 ArtinGalois.RCt.parDAll_holds ArtinGalois.CuspidalCohomologyInputs.cuspidal_eigensystem_not_sum

theorem twistedCohomologyAllShifts_of_core (hC : Core2All) (L : NumberFieldOddRank) [IsTotallyComplex L.K] : TwistedCohomologyAllShifts L :=
  twistedCohomologyOfPurity_holds clozelPurityShift_holds noHalfInt_holds (fun L _ m => integralShiftOfNormTwist_holds L (regAlgConjugateOver_of_core hC L) m)
    (fun L _ m hh => halfShiftOfHeckeTwist_holds L hh (fun m' => integralShiftOfNormTwist_holds L (regAlgConjugateOver_of_core hC L) m') m) L

theorem occurrenceIntegralLevel_of_core2 (hC : Core2All) : OccurrenceIntegralLevel :=
  occurrenceIntegralLevelOfSomeDegree_holds (fun L _ => occurrenceSomeDegreeTotallyComplex_holds L a2i ArtinGalois.RCt.parDAll_holds) (fun L _ => twistedCohomologyAllShifts_of_core hC L)
    formVecS_holds unrSat_holds totallyComplexOfForm_holds₂

end ArtinGaloisProofs.CohomologyOccurrenceReduction
