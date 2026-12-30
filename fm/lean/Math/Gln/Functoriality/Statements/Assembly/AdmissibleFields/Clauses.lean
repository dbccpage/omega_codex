import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.SatakeBounds
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.OnePlacePrerequisites
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
namespace AdmissibleField
open AdmissibleField.AdmissibleFieldTransfers
theorem admissible_field_clauses_of_baseFieldArchimedeanResults (H : Prerequisites₂) (O : In.BaseFieldArchimedeanResults) : AutomorphicRepComparison.AdmissibleModelClauses :=
  have J := ArchimedeanWeilGroup.infAll
  ⟨clause1 H J, clause6 H J, clause5 H J, tensorExactOfMonodromyZero_holds₃ H, clause3 H, clause4 H J, H.k67, oneFinite H, oneInfinite H O⟩
theorem admissibleFieldClauses_hold (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicRepComparison.AdmissibleModelClauses := admissible_field_clauses_of_baseFieldArchimedeanResults (prerequisites_holds hG) (baseFieldArchimedeanResults_of_hypothesis hG)
end AdmissibleField
