import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.MaassAtLevel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.StrongApproximation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.AdelicMaassForm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Poles
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.OrderOne
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.ConductorBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.DeterminantParity

open GeneralLinearForms.MainTheorems₃.MaassForms₂ in
theorem GeneralLinearForms.MainTheorems₃.extras : GeneralLinearForms.AdelicTransferComparison.Transfers → GeneralLinearForms.MainTheorems₃.Extras := fun t => ⟨all_number_fields_of_transfers t,
  fun K _ _ => ⟨polesSums t K, polesArtin t K⟩, fun K _ _ => ⟨zeros K, order t K⟩, fun K _ _ _ => ⟨levelBound t K, integral t K⟩,
  fun K _ _ => ⟨rootsArtin t K, fun _ => eigenU ((analytic t).systems K)⟩, atLevel t (adelisationOfMaassForms_holds s_sa) (levelBound t ℚ) (rootsArtin t ℚ) s_det s_even⟩
