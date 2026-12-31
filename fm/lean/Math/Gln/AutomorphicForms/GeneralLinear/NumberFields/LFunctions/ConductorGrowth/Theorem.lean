import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.FromLastSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.LastRowDerivatives
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.LocalIntegral
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.GrowthCondition

theorem GeneralLinearForms.Growth.main (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k] : GeneralLinearForms.Growth.ConductorGrowthTheorem k :=
  GeneralLinearForms.Growth.given k (GeneralLinearForms.Growth.s_row k) (GeneralLinearForms.Growth.s_loc k)

theorem GeneralLinearForms.NoTransfers.s_growth : GeneralLinearForms.NoTransfers.St_growth := GeneralLinearForms.NoTransfers.growth_of fun k _ _ _ =>
  have h := GeneralLinearForms.Growth.main k
  ⟨h.1, h.2.2.1, h.2.2.2.1⟩
