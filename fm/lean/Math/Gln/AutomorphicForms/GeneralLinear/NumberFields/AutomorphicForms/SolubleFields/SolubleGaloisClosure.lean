import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

namespace GeneralLinearForms.MainStatements₂

theorem goodSolubleOf [Footing] : GoodSoluble := ⟨Soluble.finalOf.2.1, fun F _ _ h =>
  Soluble.finalOf.2.2 F ⟨IntermediateField.normalClosure ℚ F (AlgebraicClosure F), _, .of_module_finite ℚ _, inferInstance, {}, h⟩⟩

theorem goodSoluble : GoodSoluble := @goodSolubleOf Footing.free

theorem good₃ : GoodResult ∧ GoodFieldComplements ∧ GoodSoluble := ⟨good₂.1, good₂.2, goodSoluble⟩

end GeneralLinearForms.MainStatements₂
