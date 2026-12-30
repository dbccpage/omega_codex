import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.VarietiesFromTransfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Main

theorem GeneralLinearForms.MainTheorems₃.everything : GeneralLinearForms.AdelicTransferComparison.Transfers → GeneralLinearForms.MainTheorems₃.Extras ∧ GeneralLinearForms.MainTheorems₃.Varieties ∧ GeneralLinearForms.Reciprocity.AlmostEverywhere :=
  fun t => ⟨GeneralLinearForms.MainTheorems₃.extras t, (GeneralLinearForms.MainTheorems₃.all t).2, GeneralLinearForms.Reciprocity.almostEverywhere t⟩
