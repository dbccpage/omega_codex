import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Consistency
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.RepresentationStatement
import Gln.Functoriality.Statements.Statements.LocalLanglands.GenericAndRegular
import Gln.Functoriality.Statements.ArchimedeanParameters.CombinedStatement
import Gln.Functoriality.Statements.Statements.AdmissibleFields.HypothesisExamples
namespace AutomorphicRepresentation
def Functoriality : Prop := Main ∧ (RigidityForMatch fun rec _ _ _ _ => Rep.Rec rec) ∧ TransferCuspidality.R.Main
def AllChecks : Prop := Checks ∧ ParameterConsistency ∧ FamLink ∧ RelUnique ∧ CuspidalityCriterion ∧ WeilDeligneDictionary.Main ∧ ArchimedeanLanglandsParameter.ArchimedeanReciprocityForReps ∧
  AdmissibleField.CheckFields ∧ AdmissibleField.CheckKernel
end AutomorphicRepresentation
