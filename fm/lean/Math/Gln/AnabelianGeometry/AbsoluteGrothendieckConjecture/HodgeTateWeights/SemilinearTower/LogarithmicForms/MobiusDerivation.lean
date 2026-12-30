import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.MobiusOrdersResidues

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section

open Polynomial
variable {k : Type} [Field k] [CharZero k] {F : Type} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] (α : k)

theorem algebraMap_X_sub_algebraMap_ne_zero : (algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α) ≠ 0 := by
  intro h
  have h1 : (RatFunc.X : RatFunc k) = algebraMap k (RatFunc k) α :=
    (algebraMap (RatFunc k) F).injective (by rw [← IsScalarTower.algebraMap_apply]; exact sub_eq_zero.1 h)
  exact RatFunc.transcendental_X (h1 ▸ isAlgebraic_algebraMap α)

theorem ratDeriv_X : ratDeriv (RatFunc.X : RatFunc k) = 1 := by
  have := ratDeriv_algebraMap_thm (k := k) Polynomial.X
  rw [RatFunc.algebraMap_X, derivative_X, map_one] at this
  exact this

theorem dx_invertedCoordField_X : (dx k (invertedCoordField F α) : Derivation k F F) (algebraMap (RatFunc k) F RatFunc.X) =
    -(algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α) ^ 2 := by
  let δ : Derivation k F F := dx k (invertedCoordField F α)
  set w : F := (algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α)⁻¹
  have hw : algebraMap (RatFunc k) F (mobiusSubst₂ α RatFunc.X) = w := by
    rw [mobiusSubst_X, map_inv₀, map_sub, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
  have hu : δ w = 1 := by
    have := extendsRatFuncDeriv_dx (k := k) (F := invertedCoordField F α) RatFunc.X
    rw [ratDeriv_X, map_one] at this
    rw [← hw]; exact this
  have hx : algebraMap (RatFunc k) F RatFunc.X = w⁻¹ + algebraMap k F α := by
    simp only [w, inv_inv]; ring
  show δ _ = _
  conv_lhs => rw [hx, map_add, Derivation.map_algebraMap, add_zero, Derivation.leibniz_inv, hu, smul_eq_mul, mul_one]
  simp only [w, inv_inv]
  rfl

theorem dx_invertedCoordField_eq (z : F) : (dx k (invertedCoordField F α) (z : invertedCoordField F α) : F) =
    -(algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α) ^ 2 * dx k F z := by
  let δ : Derivation k F F := dx k (invertedCoordField F α)
  set c : F := -(algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α) ^ 2
  have hc : c ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ (algebraMap_X_sub_algebraMap_ne_zero α))
  have hδx : δ (algebraMap (RatFunc k) F RatFunc.X) = c := dx_invertedCoordField_X α
  have hD : ExtendsRatFuncDeriv (c⁻¹ • δ) := by
    intro g
    rw [Derivation.smul_apply, derivation_algebraMap_ratFunc_chain_rule, hδx, smul_eq_mul]
    field_simp
  have := (existsUniqueExtendsRatFuncDeriv_thm (k := k) (F := F)).unique hD extendsRatFuncDeriv_dx
  have h2 := congrArg (fun D : Derivation k F F => D z) this
  simp only [Derivation.smul_apply, smul_eq_mul] at h2
  show δ z = c * dx k F z
  rw [← h2]; field_simp

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
