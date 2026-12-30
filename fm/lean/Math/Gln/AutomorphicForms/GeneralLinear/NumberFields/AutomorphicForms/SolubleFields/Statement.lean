import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.GoodFieldStatement

open NumberField

namespace GeneralLinearForms.MainStatements₂

structure GoodSoluble : Prop where
  bothWays (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K] : Group.IsSolvable Gal(K/k) → (Good k ↔ Good K)
  closure (F : Type) [Field F] [NumberField F] : Group.IsSolvable Gal(IntermediateField.normalClosure ℚ F (AlgebraicClosure F)/ℚ) → Good F

end GeneralLinearForms.MainStatements₂
