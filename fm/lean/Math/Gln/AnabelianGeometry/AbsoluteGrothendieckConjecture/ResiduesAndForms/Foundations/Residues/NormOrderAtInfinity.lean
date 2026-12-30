import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.OrdersAtInfinity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.NormOrder

noncomputable section

open Polynomial UniqueFactorizationMonoid
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem twist_isScalarTower :
    @IsScalarTower k (RatFunc k) F _
      (((algebraMap (RatFunc k) F).comp (fin_inv k).toRingHom).toAlgebra.toSMul) _ := by
  refine @IsScalarTower.of_algebraMap_eq k (RatFunc k) F _ _ _ _
    (((algebraMap (RatFunc k) F).comp (fin_inv k).toRingHom).toAlgebra) _ ?_
  intro c
  show algebraMap k F c = algebraMap (RatFunc k) F (fin_inv k (algebraMap k (RatFunc k) c))
  rw [fin_inv_C, ← IsScalarTower.algebraMap_apply]

theorem twist_liesOver_X_iff (W : Place k F) :
    @LiesOver k _ F _ (((algebraMap (RatFunc k) F).comp (fin_inv k).toRingHom).toAlgebra) _ W X ↔
      LiesOverInfty W := by
  show W.1.valuation (algebraMap (RatFunc k) F (fin_inv k (algebraMap k[X] (RatFunc k) X))) < 1 ↔
    1 < W.1.valuation (algebraMap (RatFunc k) F RatFunc.X)
  have h0 : 0 < W.1.valuation (algebraMap (RatFunc k) F RatFunc.X) := by
    rw [zero_lt_iff, Ne, map_eq_zero, map_eq_zero]; exact RatFunc.X_ne_zero
  rw [RatFunc.algebraMap_X, fin_inv_X, map_inv₀, map_inv₀]
  exact inv_lt_one₀ h0

theorem ord_norm_eq_infty [IsAlgClosed k] (V : Place k F) (hV : LiesOverInfty V) {t : F}
    (ht : IsUnif V t) (hunit : ∀ W : Place k F, LiesOverInfty W → W ≠ V → W.1.valuation t = 1) :
    ((Algebra.norm (RatFunc k) t).denom.natDegree : ℤ) -
      (Algebra.norm (RatFunc k) t).num.natDegree = 1 := by
  have hfd := fin_finiteDimensional (F := F) (fin_inv k)
  have h := @ord_norm_eq k _ _ F _ (((algebraMap (RatFunc k) F).comp (fin_inv k).toRingHom).toAlgebra)
    hfd _ twist_isScalarTower _ V X monic_X irreducible_X ((twist_liesOver_X_iff V).mpr hV) t ht
    (fun W hW hWV => hunit W ((twist_liesOver_X_iff W).mp hW) hWV)
  rw [twist_norm] at h
  have hN : Algebra.norm (RatFunc k) t ≠ 0 := Algebra.norm_ne_zero_iff.mpr ht.1
  rw [← twist_ordAt_fin_inv hN, h]

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
