import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.Functoriality
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.CapelliParabolic
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Main
import Gln.Functoriality.Statements.Assembly.AdmissibleFields.Main
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormParameter
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Main
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.InducedQuotient
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.TemperedInfinitePlace
import Gln.Functoriality.Statements.AutomorphicRepresentations.GaloisParameterUniqueness
import Gln.Functoriality.Statements.CentreFiniteness.Main
import Gln.Functoriality.Statements.Assembly.LocalLanglands.HarrisTaylorMain
import Gln.Functoriality.Statements.Assembly.CompletedLFunctions.Main
namespace AutomorphicRepMainTheorems
theorem functorialityOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → AutomorphicRepresentation.Functoriality := AutomorphicRepresentation.functorialityOf
theorem formsOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → AutomorphicRepresentation.FunctorialityFormalSums ∧ AutomorphicRepresentation.FunctorialityAutomorphicConstituents ∧ AutomorphicRepresentation.FunctorialityFiniteComponents ∧ AutomorphicRepresentation.FunctorialityFiniteAndTempered := fun hG =>
  ⟨AutomorphicRepComparison.main0G hG, ⟨AutomorphicRepComparison.main0G hG, AutomorphicRepresentation.langlands⟩,
    AutomorphicRepComparison.main2 (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) WeilDeligneDictionary.gN0 (AdmissibleField.admissibleFieldClauses_hold hG) (LocalCorrespondence.llc_of_GA1 hG) IsobaricSumTheory.a2I (InducedModule.lQ2 IsobaricSumTheory.inducedModule_admissible IsobaricSumTheory.a2I),
    AutomorphicRepComparison.main3 (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) WeilDeligneDictionary.gN0 (AdmissibleField.admissibleFieldClauses_hold hG) (LocalCorrespondence.llc_of_GA1 hG) IsobaricSumTheory.a2I (InducedModule.lQ3 IsobaricSumTheory.inducedModule_admissible IsobaricSumTheory.a2I)⟩
theorem checksOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → AutomorphicRepresentation.AllChecks := AutomorphicRepresentation.allChecksOf
theorem checks3Of : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → AutomorphicRepresentation.TemperednessAndRigidity := fun hG =>
  ⟨AutomorphicRepComparison.tTi (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) CyclicBaseChange.V.l2_converse_at_infinity, AutomorphicRepComparison.tGu WeilDeligneDictionary.gExt, AutomorphicRepComparison.tQr (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG)⟩
theorem localLanglandsOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → LocalCorrespondence.LLC ∧ LocalCorrespondence.Checks ∧ LocalCorrespondence.Harmonic ∧ LocalCorrespondence.Further ∧ LocalLanglandsLocalField.LocalLanglandsCorrespondence₅ := LocalCorrespondence.llc_all_of_GA1
theorem harrisTaylorOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → LocalCorrespondence.HarrisTaylorCorrespondence ∧ LocalLanglandsLocalField.HarrisTaylorLocalFields := LocalCorrespondence.harrisTaylor_of_GA1
theorem transfersAutOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → IsobaricSumTheory.TransfersAut := IsobaricSumTheory.transfersAut
theorem cuspidality_of_assumption : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → TransferCuspidality.Main ∧ TransferCuspidality.Extra ∧ TransferCuspidality.R.Main := TransferCuspidality.allG
theorem fieldsOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → AdmissibleField.TransfersOverAdmissibleFields ∧ AdmissibleField.OneTemperedPlaceSuffices ∧ AdmissibleField.CheckFields ∧ AdmissibleField.CheckKernel ∧ AdmissibleField.SolubleConjugationFieldExamples := AdmissibleField.functoriality_and_oneTemperedPlace_admissible
theorem infinityOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → ArchimedeanLanglandsParameter.TotallyRealTransfersAtInfinity ∧ ArchimedeanLanglandsParameter.Adm := fun hG =>
  ⟨ArchimedeanWeilGroup.theoremCInfOf (ModusPonensForm.ConditionalMainTheorem.main hG), ArchimedeanWeilGroup.admOf (AdmissibleField.theoremD hG)⟩
theorem conductorsOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → WeilDeligneDictionary.Main ∧ WeilDeligneDictionary.Conductors ∧ WeilDeligneDictionary.Levels := fun hG =>
  have e := WeilDeligneDictionary.everything (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)
  ⟨e.1, e.2.1, e.2.2.1⟩
theorem lFunctionsOf : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary → CompletedLFunctionResults.Main := CompletedLFunctionResults.completedLFunctions_main
theorem admKernel_eq (K : Type) [Field K] [NumberField K] : AutomorphicRepresentation.AdmKernel K = AdmissibleField.AdmKernel K := rfl
theorem langlands : AutomorphicRepresentation.Langlands ∧ IsobaricSumTheory.InfConst ∧ IsobaricSumTheory.IsobaricSumAutomorphic := ⟨IsobaricSumTheory.langlands, IsobaricSumTheory.infConst, IsobaricSumTheory.isobAut⟩
theorem centre : AutomorphicRepresentation.CentreCheck := AutomorphicRepComparison.centreCheck
theorem parameters : ArchimedeanLanglandsParameter.ArchimedeanReciprocityForForms ∧ ArchimedeanLanglandsParameter.ArchimedeanReciprocityForReps := ⟨ArchimedeanWeilGroup.mainForm, ArchimedeanWeilGroup.mainRep⟩
theorem functoriality : AutomorphicRepresentation.Functoriality := functorialityOf ModusPonensForm.ga1
theorem forms : AutomorphicRepresentation.FunctorialityFormalSums ∧ AutomorphicRepresentation.FunctorialityAutomorphicConstituents ∧ AutomorphicRepresentation.FunctorialityFiniteComponents ∧ AutomorphicRepresentation.FunctorialityFiniteAndTempered := formsOf ModusPonensForm.ga1
theorem checks : AutomorphicRepresentation.AllChecks := checksOf ModusPonensForm.ga1
theorem checks3 : AutomorphicRepresentation.TemperednessAndRigidity := checks3Of ModusPonensForm.ga1
theorem localLanglands : LocalCorrespondence.LLC ∧ LocalCorrespondence.Checks ∧ LocalCorrespondence.Harmonic ∧ LocalCorrespondence.Further ∧ LocalLanglandsLocalField.LocalLanglandsCorrespondence₅ := localLanglandsOf ModusPonensForm.ga1
theorem harrisTaylor : LocalCorrespondence.HarrisTaylorCorrespondence ∧ LocalLanglandsLocalField.HarrisTaylorLocalFields := harrisTaylorOf ModusPonensForm.ga1
theorem transfersAut : IsobaricSumTheory.TransfersAut := transfersAutOf ModusPonensForm.ga1
theorem cuspidality : TransferCuspidality.Main ∧ TransferCuspidality.Extra ∧ TransferCuspidality.R.Main := cuspidality_of_assumption ModusPonensForm.ga1
theorem fields : AdmissibleField.TransfersOverAdmissibleFields ∧ AdmissibleField.OneTemperedPlaceSuffices ∧ AdmissibleField.CheckFields ∧ AdmissibleField.CheckKernel ∧ AdmissibleField.SolubleConjugationFieldExamples := fieldsOf ModusPonensForm.ga1
theorem infinity : ArchimedeanLanglandsParameter.TotallyRealTransfersAtInfinity ∧ ArchimedeanLanglandsParameter.Adm := infinityOf ModusPonensForm.ga1
theorem conductors : WeilDeligneDictionary.Main ∧ WeilDeligneDictionary.Conductors ∧ WeilDeligneDictionary.Levels := conductorsOf ModusPonensForm.ga1
theorem lFunctions : CompletedLFunctionResults.Main := lFunctionsOf ModusPonensForm.ga1
end AutomorphicRepMainTheorems
