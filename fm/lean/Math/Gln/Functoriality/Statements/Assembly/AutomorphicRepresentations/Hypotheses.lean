import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.Assembly.LocalGlobal.RegularParameters
import Gln.Functoriality.Statements.Assembly.LocalGlobal.SymmetricPowerTwists
import Gln.Functoriality.Statements.ArchimedeanParameters.ExistenceUniquenessWeights
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Main
import Gln.Functoriality.SmallRank.Assembly.MainTheorems.ConditionalDeclarations
namespace AutomorphicRepComparison
theorem automorphicHypotheses_of_assumption (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) : AutomorphicHypotheses :=
  have s := ModusPonensForm.LL.LocalLanglandsConsequences.supercuspidalCorrespondenceExists_holds₃ hG
  automorphicHypotheses_of_components s (ModusPonensForm.ConditionalMainTheorem.parU hG) (ModusPonensForm.ConditionalMainTheorem.jacB hG) (WeilDeligneDictionary.dictionary_of_supercuspidal_correspondence s) (WeilDeligneDictionary.moreS s) ArchimedeanWeilGroup.archimedeanDictionary_holds
theorem main_of_admissibleModelClauses (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (d : AdmissibleModelClauses) : AutomorphicRepresentation.FunctorialityFormalSums := main0 (automorphicHypotheses_of_assumption hG) WeilDeligneDictionary.gN0 d (LocalCorrespondence.llc_of_GA1 hG)
end AutomorphicRepComparison
