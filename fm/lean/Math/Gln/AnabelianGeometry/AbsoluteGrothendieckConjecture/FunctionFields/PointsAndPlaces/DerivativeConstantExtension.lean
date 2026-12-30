import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionUniqueness

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
variable {k' : Type} [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'] {F' : Type} [Field F']
  [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F'] [Algebra k' F']
  [IsScalarTower k' (RatFunc k') F'] {ι : F →+* F'}

def pt_E (ι : F →+* F') (a : F) : F' := dx k' F' (ι a) - ι (dx k F a)

theorem pt_E_add (a b : F) : pt_E (k := k) (k' := k') ι (a + b) = pt_E (k := k) (k' := k') ι a + pt_E (k := k) (k' := k') ι b := by
  unfold pt_E; rw [map_add, map_add, map_add, map_add]; ring

theorem pt_E_mul (a b : F) : pt_E (k := k) (k' := k') ι (a * b) =
    ι a * pt_E (k := k) (k' := k') ι b + ι b * pt_E (k := k) (k' := k') ι a := by
  unfold pt_E
  rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, map_mul, map_mul]
  ring

theorem pt_E_const (hι : IsConstExt k k' ι) (c : k) : pt_E (k := k) (k' := k') ι (algebraMap k F c) = 0 := by
  unfold pt_E
  rw [hι.const, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero, sub_zero]

theorem pt_E_X (hι : IsConstExt k k' ι) :
    pt_E (k := k) (k' := k') ι (algebraMap (RatFunc k) F RatFunc.X) = 0 := by
  unfold pt_E
  have h1 : constExt k k' RatFunc.X = RatFunc.X := by
    rw [constExt_eq_ratMap_thm]
    simp [ratMap, RatFunc.num_X, RatFunc.denom_X]
  have hX : ∀ (L : Type) [Field L] [CharZero L], ratDeriv (RatFunc.X : RatFunc L) = 1 := by
    intro L _ _
    rw [← RatFunc.algebraMap_X, ratDeriv_algebraMap_thm, Polynomial.derivative_X, map_one]
  rw [hι.base, h1, extendsRatFuncDeriv_dx, extendsRatFuncDeriv_dx, hX, hX, map_one, map_one, map_one, sub_self]

theorem pt_E_div {a b : F} (hb : b ≠ 0) (ha : pt_E (k := k) (k' := k') ι a = 0)
    (hb' : pt_E (k := k) (k' := k') ι b = 0) : pt_E (k := k) (k' := k') ι (a / b) = 0 := by
  have h := pt_E_mul (k := k) (k' := k') (ι := ι) b (a / b)
  rw [mul_div_cancel₀ a hb, ha, hb', mul_zero, add_zero] at h
  have hι0 : ι b ≠ 0 := (_root_.map_ne_zero ι).2 hb
  exact (mul_eq_zero.1 h.symm).resolve_left hι0

theorem pt_E_poly (hι : IsConstExt k k' ι) (q : Polynomial k) :
    pt_E (k := k) (k' := k') ι (algebraMap (RatFunc k) F (algebraMap (Polynomial k) (RatFunc k) q)) = 0 := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [show algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c) = algebraMap k (RatFunc k) c from
      (IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k) c).symm,
      ← IsScalarTower.algebraMap_apply]
    exact pt_E_const hι c
  | add p q hp hq => rw [map_add, map_add, pt_E_add, hp, hq, add_zero]
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, pt_E_mul, h, RatFunc.algebraMap_X, pt_E_X hι]
    ring

theorem pt_E_base (hι : IsConstExt k k' ι) (g : RatFunc k) :
    pt_E (k := k) (k' := k') ι (algebraMap (RatFunc k) F g) = 0 := by
  rw [← RatFunc.num_div_denom g, map_div₀]
  refine pt_E_div ?_ (pt_E_poly hι _) (pt_E_poly hι _)
  rw [Ne, map_eq_zero_iff _ (algebraMap (RatFunc k) F).injective]
  exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)

theorem pt_E_aeval (hι : IsConstExt k k' ι) (a : F) (P : Polynomial (RatFunc k)) :
    pt_E (k := k) (k' := k') ι (Polynomial.aeval a P) =
      ι (Polynomial.aeval a (Polynomial.derivative P)) * pt_E (k := k) (k' := k') ι a := by
  induction P using Polynomial.induction_on with
  | C c => rw [Polynomial.aeval_C, pt_E_base hι, Polynomial.derivative_C, map_zero, map_zero, zero_mul]
  | add p q hp hq => rw [map_add, pt_E_add, hp, hq, Polynomial.derivative_add, map_add, map_add, add_mul]
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc]
    generalize Polynomial.C c * Polynomial.X ^ n = Q at h ⊢
    rw [map_mul, pt_E_mul, h, Polynomial.aeval_X, Polynomial.derivative_mul, Polynomial.derivative_X,
      mul_one, map_add, map_mul, Polynomial.aeval_X, map_add, map_mul]
    ring

theorem dx_map_constExt (hι : IsConstExt k k' ι) (a : F) : dx k' F' (ι a) = ι (dx k F a) := by
  have hsep : (minpoly (RatFunc k) a).Separable := Algebra.IsSeparable.isSeparable (RatFunc k) a
  have h0 := pt_E_aeval (k := k) (k' := k') hι a (minpoly (RatFunc k) a)
  rw [minpoly.aeval, show pt_E (k := k) (k' := k') ι 0 = 0 by simp [pt_E]] at h0
  have hne : ι (Polynomial.aeval a (Polynomial.derivative (minpoly (RatFunc k) a))) ≠ 0 :=
    (_root_.map_ne_zero ι).2 (hsep.aeval_derivative_ne_zero (minpoly.aeval _ a))
  have := (mul_eq_zero.1 h0.symm).resolve_left hne
  exact sub_eq_zero.1 this

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
