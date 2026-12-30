import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.Rationality
import Gln.AnabelianGeometry.Foundations.Curves.FieldOfDefinition.Main
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.LocalRingMain
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Main02
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.ClosedFieldCriterion
import Gln.AnabelianGeometry.Foundations.Curves.LeadingCoefficient.Main
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.Main
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.Rationality
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantalTheta.Uniqueness
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.Main
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Main
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.RelativeMain
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Main02
import Gln.AnabelianGeometry.Foundations.Algebra.QuadraticFunctions.FromSymmetricBilinear
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.Connectedness
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.Avoidance
import Gln.AnabelianGeometry.Foundations.Curves.Frames.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Subgroup
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.Difference
import Gln.AnabelianGeometry.Foundations.Curves.ClassRepresentatives.EffectiveRationality
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.GenericDimension
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.Main
import Gln.AnabelianGeometry.Foundations.Curves.ClassRepresentatives.GenericMain
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSpecialization.JacobianMain
import Gln.AnabelianGeometry.Foundations.Curves.Frames.ChangeOfFrame
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.Main
import Gln.AnabelianGeometry.Foundations.Curves.Frames.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSymmetry.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaLevelOne.Main
import Gln.AnabelianGeometry.Foundations.Curves.MovingMultiples.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Main

namespace PadicSections
namespace G
namespace JacobianConstruction

open ThetaVarieties

theorem j0 : J0 := j0_of laurentExpansion_Cf_holds
theorem jp : RationalSpanStatement := Jp_of_Cf laurentExpansion_Cf_holds
theorem jacobian_premise_holds : CurveWithFormSecondStatement := curveWithFormSecondStatement_of_rationalSpan jp
theorem ac : ThetaVarieties.PlaceDivisorThirdStatement := ac_of gn_holds₃
theorem pc : GaloisActionFirstClause := rationalPlaceClosedFieldCriterion_of gn_holds₃ ac placeDivisorSecondStatement_holds
theorem av : PlaceDivisorSixthStatement := placeDivisorSixthStatement_of_genericValues genericValuesStatement_holds placeDivisorSecondStatement_holds
theorem fr : Fr := fr_of gn_holds₃ placeDivisorSecondStatement_holds av
theorem cnn : Cnn := cnn_of av
theorem uq : PlaceDivisorEighthStatement := placeDivisorEighthStatement_of cnn
theorem jhL : JhL := determinantalThetaRationality_of placeDivisorSecondStatement_holds
theorem j8 : J8 := placeSpecialization_of gn_holds₃ placeDivisorSecondStatement_holds
theorem j8L : J8L := relativePlaceSpecialization_of gn_holds₃ placeDivisorSecondStatement_holds genericValuesStatement_holds
theorem ra : PlaceDivisorFifthStatement := placeDivisorFifthStatement_of rationalDivisorDifference_holds
theorem j5 : J5 := divisorClassField_of ra rationalDivisorDifference_holds ac gn_holds₃ genericValuesStatement_holds placeDivisorSecondStatement_holds
theorem jc : ThetaVarieties.PlaceDivisorTwelfthStatement := placeDivisorTwelfthStatement_of j5 pc ac
theorem ja : CurveWithFormFirstStatement := curveWithFormFirstStatement_of placeDivisorSeventhStatement_holds quadratic_Qb_holds uq
theorem j2 : J2 := j2_of placeDivisorSeventhStatement_holds uq
theorem j4 : J4 := frameGaloisEquivariance_of placeDivisorSeventhStatement_holds quadratic_Qb_holds uq ac
theorem j3c : J3c := thetaSymmetry_of uq
theorem j7b : J7b := jacobianThetaSpecialization_of gn_holds₃ placeDivisorNinthStatement_holds placeDivisorFourthStatement_holds quadratic_Qb_holds ja placeDivisorSeventhStatement_holds cnn placeDivisorSecondStatement_holds av
theorem j6 (h : CurveWithFormFifthStatement) : J6 := genericTuples_of gn_holds₃ placeDivisorSecondStatement_holds ac genericValuesStatement_holds pc av j8 j8L (placeDivisorEleventhStatement_of h) j5 h
theorem j6c (h : CurveWithFormFifthStatement) : J6c := genericDimension_of (placeDivisorEleventhStatement_of h) j8 h j8L av placeDivisorSecondStatement_holds
theorem j12 (h : CurveWithFormFifthStatement) : JacobianTwelfthClause := jacobianTwelfthClause_of_placeDivisorStatements j8 j8L h j5 pc ac placeDivisorNinthStatement_holds av
theorem jg (h : CurveWithFormFifthStatement) : PlaceDivisorFifteenthStatement := placeDivisorFifteenthStatement_of j5 pc ac ra (j6 h) genericValuesStatement_holds placeDivisorSecondStatement_holds (rationalPointOfUniformizer_of gn_holds₃) (placeDivisorEleventhStatement_of h) j8 h j8L av
theorem j7a (h : CurveWithFormFifthStatement) : J7a := thetaNetRationality_of c0_of j5 (j6 h) (jg h) placeDivisorSecondStatement_holds genericValuesStatement_holds j0 ja j2 j4 jacobian_premise_holds ac
theorem j1v (h : CurveWithFormFifthStatement) : J1v := thetaRestriction_of placeDivisorSeventhStatement_holds placeDivisorFourthStatement_holds jhL genericValuesStatement_holds placeDivisorSecondStatement_holds (placeDivisorEleventhStatement_of h) j8L jp gn_holds₃ ac pc av
theorem j10 (h : CurveWithFormFifthStatement) : JacobianTenthClause := jacobianTenthClause_of_placeDivisorStatements placeDivisorSeventhStatement_holds placeDivisorFourthStatement_holds jhL genericValuesStatement_holds placeDivisorSecondStatement_holds (placeDivisorEleventhStatement_of h) j8L jp gn_holds₃ ac pc av uq
theorem mv0 (h : CurveWithFormFifthStatement) : PlaceDivisorFourteenthStatement := placeDivisorFourteenthStatement_of jc j5 (j6 h) placeDivisorSecondStatement_holds (j12 h) ac h j8 j8L

theorem jac_of (h : CurveWithFormFifthStatement) (hEv : GaloisActionSecondClause) (h13 : JacobianThirteenthClause) : Jac :=
  jacOf_of c0_of laurentExpansion_Cf_holds gn_holds₃ placeDivisorSecondStatement_holds ac genericValuesStatement_holds fr pc j0 j2 j4 hEv jacobian_premise_holds j5 jc (j6 h) (j6c h) h j8 j8L (j7a h) j7b
    j9_holds (j10 h) (mv0 h) (j12 h) h13

end JacobianConstruction
end G
end PadicSections
