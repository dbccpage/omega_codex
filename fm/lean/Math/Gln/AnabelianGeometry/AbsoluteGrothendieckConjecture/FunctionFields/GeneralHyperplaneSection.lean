import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PointsAndPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.GeneralHyperplaneSection.GeneralMember

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem hyp : GeneralMemberSimpleZeros k F := generalMemberSimpleZeros_holds₂

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
