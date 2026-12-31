import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.Products
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.GlobalClauses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.LocalClauses
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodField.MaassFormsAtLevel

namespace GeneralLinearForms.Fields

theorem endGlobal (C : Descent.Core) : EndGlobal := endGlobal_of s_start s_add s_more C
theorem endGood (lo : GoodFieldModel.EndLocal) (C : Descent.Core) : EndGood := endGood_of s_added s_level lo C (endGlobal C)
theorem endTowers (lo : GoodFieldModel.EndLocal) (C : Descent.Core) (p : LanglandsGroupStatements.PrimeSteps) : EndTowers := endTowers_of (endGood lo C) p

end GeneralLinearForms.Fields
