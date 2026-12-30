import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.CharacterParameters
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.Prerequisites
namespace AdmissibleField
theorem theoremD (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TransfersOverAdmissibleFields := AdmissibleFieldTransfers.theoremD (prerequisites_holds hG)
theorem tensorCM (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TensorProductOverCMFields := AdmissibleFieldTransfers.tensorCM (prerequisites_holds hG)
theorem admissible_field_theorem_of_GA1 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AdmissibleFieldTheorem.Thm := admissibleFieldTheorem_of_mainTheorem (theoremD hG)
theorem tensorExactOfMonodromyZero_of_hypothesis (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : In.TensorExactOfMonodromyZero := AdmissibleFieldTransfers.tensorExactOfMonodromyZero_holds₃ (prerequisites_holds hG)
end AdmissibleField
