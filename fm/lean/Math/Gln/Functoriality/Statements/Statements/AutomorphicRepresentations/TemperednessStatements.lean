import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasimirStatements
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
namespace AutomorphicRepComparison
open AutomorphicRepresentation
def TQr : Prop := AutomorphicHypotheses → QuotRigid
def TTi : Prop := AutomorphicHypotheses → CyclicBaseChange.V.ArchimedeanTemperedConverse → TemperednessAtInfinitePlace
def TGu : Prop := WeilDeligneDictionary.CompletionExtensionExistence → GalUnique
end AutomorphicRepComparison
