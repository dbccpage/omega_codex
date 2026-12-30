import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Clifford.EqualityCase

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem g0 : GenusZeroStatement k F := cl_g0

theorem cliffordInequality_holds₃ : CliffordInequality k F := cliffordInequality_holds

theorem clifford_equality_case : CliffordEqualityCase k F := cliffordEqualityCase_holds

theorem sep : CanonicalSeparatesUnlessHyperelliptic k F := cl_sep

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
