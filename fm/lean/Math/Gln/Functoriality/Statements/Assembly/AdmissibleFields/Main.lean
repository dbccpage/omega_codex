import Gln.Functoriality.Statements.Assembly.AdmissibleFields.MainTheorem
import Gln.Functoriality.Statements.AutomorphicForms.AdmissibleFields.SatakeBounds
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.OnePlacePrerequisites
namespace AdmissibleField
theorem theoremD0 (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : WeakTransfersOverAdmissibleFields := AdmissibleFieldTransfers.weakFunctorialityOverAdmissibleFields_holds (prerequisites_holds hG)
theorem theoremOne (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : OneTemperedPlaceSuffices := AdmissibleFieldTransfers.theoremOne (prerequisites_holds hG) (baseFieldArchimedeanResults_of_hypothesis hG)
theorem exactLifts (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : In.Exact ∧ In.ExRes ∧ In.ExInd ∧ In.ExSym ∧ In.ArtinMatchingEverywhere ∧ In.Lifts ∧ In.WeakTensorProductsExist ∧ In.T3A :=
  AdmissibleFieldTransfers.exactAll (prerequisites_holds hG)
theorem functoriality_and_oneTemperedPlace_admissible (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : TransfersOverAdmissibleFields ∧ OneTemperedPlaceSuffices ∧ CheckFields ∧ CheckKernel ∧ SolubleConjugationFieldExamples :=
  ⟨theoremD hG, theoremOne hG, checkFields, checkKernel, checkMore⟩
end AdmissibleField
