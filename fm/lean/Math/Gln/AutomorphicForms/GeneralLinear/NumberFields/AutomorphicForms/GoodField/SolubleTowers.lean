import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Assembly.GaussianField.Unconditional

namespace GeneralLinearForms.Fields

theorem final : EndGood := endGood GoodFieldModel.endLocal NoTransfers.end_core
theorem towers : LanglandsGroupStatements.PrimeSteps → EndTowers := endTowers GoodFieldModel.endLocal NoTransfers.end_core

end GeneralLinearForms.Fields
