import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalTheorems
import Gln.Functoriality.Statements.ArchimedeanParameters.ContinuousCharacters
namespace CompletedLFunctionResults
theorem h1G (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : H1 := CompletedLFunctionTheory.hOne (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) ArchimedeanWeilGroup.mainRep.2.2.2.1
theorem h2G (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : H2 :=
  CompletedLFunctionTheory.hTwo (AutomorphicRepComparison.automorphicHypotheses_of_assumption hG) ArchimedeanWeilGroup.mainRep.2.2.2.1 (AdmissibleField.admissibleFieldClauses_hold hG) TransferCuspidality.CuspidalityAssembly.localIsogenyCalculus_holds (TransferCuspidality.cuspidality_main hG).2.2.1 (TransferCuspidality.cuspidality_main hG).2.2.2.1
    (AutomorphicRepComparison.tLa (WeilDeligneDictionary.checksS (ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG)))
theorem completedLFunctions_main (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : Main := ⟨h1G hG, h2G hG, CompletedLFunctionTheory.nonVac, CompletedLFunctionTheory.coord⟩
end CompletedLFunctionResults
