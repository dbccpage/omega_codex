import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz.Formula

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

section
variable {F' : Type} [Field F'] [Algebra F F'] [FiniteDimensional F F'] [Algebra (RatFunc k) F']
  [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F'] [IsScalarTower k F F']

theorem dx_algebraMap_chain_rule₂ (a : F) : dx k F' (algebraMap F F' a) =
    algebraMap F F' (dx k F a) * dx k F' (algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X)) :=
  dx_algebraMap_chain_rule a

theorem formOrder_pullback {V' : Place k F'} {V : Place k F} (h : V'.1.comap (algebraMap F F') = V.1) {t : F}
    (ht : IsUnif V t) {f : F} (hf : f ≠ 0) :
    formOrder₂ V' (algebraMap F F' f * dx k F' (algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X))) =
      ord V' (algebraMap F F' t) * formOrder₂ V f + ord V' (algebraMap F F' t) - 1 :=
  ordw_pullback_local_riemannHurwitz h ht hf
end

theorem rh : RiemannHurwitzFormula k F := riemannHurwitzFormula_holds₃

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
