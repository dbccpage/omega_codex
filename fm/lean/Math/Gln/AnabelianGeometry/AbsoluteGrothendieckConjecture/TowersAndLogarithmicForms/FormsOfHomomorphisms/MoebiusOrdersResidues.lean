import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.MoebiusFunctionField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace

namespace AbsoluteGrothendieck.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section

open Polynomial
variable {k : Type} [Field k] [CharZero k] {F : Type} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]

theorem algebraMap_ratFunc_polynomial_eq_aeval_X (q : k[X]) : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) =
    aeval (algebraMap (RatFunc k) F RatFunc.X) q := by
  rw [aeval_algebraMap_apply]
  congr 1
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, aeval_mul,
      aeval_C, aeval_X_pow, RatFunc.algebraMap_eq_C]

theorem derivation_algebraMap_ratFunc_eq_ratDeriv_mul (δ : Derivation k F F) (r : RatFunc k) :
    δ (algebraMap (RatFunc k) F r) = algebraMap (RatFunc k) F (ratDeriv r) * δ (algebraMap (RatFunc k) F RatFunc.X) := by
  have hinj := (algebraMap (RatFunc k) F).injective
  have hd : (algebraMap k[X] (RatFunc k) r.denom) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 r.denom_ne_zero
  have hd' : aeval (algebraMap (RatFunc k) F RatFunc.X) r.denom ≠ 0 := by
    rw [← algebraMap_ratFunc_polynomial_eq_aeval_X]; exact (map_ne_zero_iff _ hinj).2 hd
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, algebraMap_ratFunc_polynomial_eq_aeval_X, algebraMap_ratFunc_polynomial_eq_aeval_X, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  unfold ratDeriv
  rw [map_div₀, map_pow, algebraMap_ratFunc_polynomial_eq_aeval_X, algebraMap_ratFunc_polynomial_eq_aeval_X, map_sub, map_mul, map_mul]
  simp only [smul_eq_mul]
  field_simp

end
end AbsoluteGrothendieck.CrossedProductTowers.DE
