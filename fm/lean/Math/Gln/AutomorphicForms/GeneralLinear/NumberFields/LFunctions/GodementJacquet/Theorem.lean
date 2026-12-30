import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.UnconditionalFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromPotentialAutomorphy

open GeneralLinearForms.MainTheorems₃ GeneralLinearForms.Link GeneralLinearForms.Local in
theorem GeneralLinearForms.GodementJacquetLocalFactors.result (t : GeneralLinearForms.AdelicTransferComparison.Transfers) : GeneralLinearForms.GodementJacquetLocalFactors.Result := ⟨GeneralLinearForms.GodementJacquetLocalFactors.free, fun K _ _ _ =>
  GeneralLinearForms.GodementJacquetLocalFactors.epsilon K (GeneralLinearForms.EpsilonFactors₂.s_eps K (GeneralLinearForms.EpsilonFactors₂.base_of (G.ur ((analytic t).ramanujan K).1) ((analytic t).riemann K).2.1))⟩
