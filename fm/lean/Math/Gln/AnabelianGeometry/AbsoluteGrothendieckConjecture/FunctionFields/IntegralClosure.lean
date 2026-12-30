import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.IntegralClosure.IntegralBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.IntegralClosure.StrongApproximation

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem f4 : IntegralClosureStrongApproximation k F := ⟨mem_regularOffInfinity_iff_isIntegralElem, exists_integral_basis_regularOffInfinity, strong_approximation_off_infinity⟩

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
