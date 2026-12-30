import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.ThreePointRigidity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.ActionOnFunctionField

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.OM
open scoped IntermediateField
noncomputable section

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem const_eq_of_valuation_sub_lt_one₄ (V : Place k F) {z : F} {a b : k} (ha : V.1.valuation (z - algebraMap k F a) < 1)
    (hb : V.1.valuation (z - algebraMap k F b) < 1) : a = b := by
  have h5 : V.1.valuation (algebraMap k F (b - a)) < 1 := by
    have e : algebraMap k F (b - a) = (z - algebraMap k F a) + -(z - algebraMap k F b) := by
      rw [map_sub]; ring
    rw [e]
    exact Valuation.map_add_lt _ ha (by rw [Valuation.map_neg]; exact hb)
  rw [val_lt_one_iff, ord_const] at h5
  rcases h5 with h | h
  · exact (sub_eq_zero.1 ((map_eq_zero_iff _ (algebraMap k F).injective).1 h)).symm
  · norm_num at h

open Classical in
def valueAtPlace₄ (V : Place k F) (z : F) : k :=
  if h : z ∈ V.1 then Classical.choose (exists_value_thm V h) else 0

theorem valuation_sub_placeValue_lt_one₄ (V : Place k F) {z : F} (h : z ∈ V.1) : V.1.valuation (z - algebraMap k F (valueAtPlace₄ V z)) < 1 := by
  rw [valueAtPlace₄, dif_pos h]
  exact Classical.choose_spec (exists_value_thm V h)

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
