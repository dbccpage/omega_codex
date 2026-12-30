import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.ProPCase

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem stab : StabilityStatement k F := by
  intro M _ _ _ _ _ N ε O V t hN hε hεc hO ht
  exact exists_stabiliser_with_prescribed_ratio_values hO ht N ε hN hε hεc

theorem placeStabiliserProP_holds₂ : PlaceStabiliserProP k F := placeStabiliserProP_of_markedIsomorphismsStable stab

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
