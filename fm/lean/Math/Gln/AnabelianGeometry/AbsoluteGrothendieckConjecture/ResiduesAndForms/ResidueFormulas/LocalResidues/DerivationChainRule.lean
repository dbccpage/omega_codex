import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.PlacesComparisonStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation

open Polynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.Res

section Chain

variable {k : Type} [Field k] [CharZero k] {F : Type} [Field F] [Algebra k F]
  [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F]

theorem derivation_polynomial_mul_X (D : Derivation k F F) (p : k[X])
    (hp : D (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (derivative p)) *
        D (algebraMap (RatFunc k) F RatFunc.X)) :
    D (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (p * X))) =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (derivative (p * X))) *
        D (algebraMap (RatFunc k) F RatFunc.X) := by
  rw [derivative_mul, derivative_X, mul_one, map_mul, map_mul, RatFunc.algebraMap_X,
    Derivation.leibniz, hp, map_add, map_add, map_mul, map_mul, RatFunc.algebraMap_X, smul_eq_mul,
    smul_eq_mul]
  ring

theorem derivation_polynomial_eq_derivative_mul (D : Derivation k F F) (p : k[X]) :
    D (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (derivative p)) *
        D (algebraMap (RatFunc k) F RatFunc.X) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [derivative_C, map_zero, map_zero, zero_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
      ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, derivative_add, map_add, map_add, add_mul]
  | monomial n a hn =>
    rw [pow_succ, ← mul_assoc]
    exact derivation_polynomial_mul_X D _ hn

theorem derivation_ratFunc_eq_ratDeriv_mul (D : Derivation k F F) (g : RatFunc k) :
    D (algebraMap (RatFunc k) F g) =
      algebraMap (RatFunc k) F (ratDeriv g) * D (algebraMap (RatFunc k) F RatFunc.X) := by
  have hq : (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom)) ≠ 0 := by
    rw [_root_.map_ne_zero, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))]
    exact g.denom_ne_zero
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, Derivation.leibniz_div, derivation_polynomial_eq_derivative_mul, derivation_polynomial_eq_derivative_mul, ratDeriv]
  simp only [map_div₀, map_sub, map_mul, map_pow, smul_eq_mul]
  field_simp

end Chain

theorem presentationChainRule_holds : presentationChainRule := by
  intro k _ _ F₁ _ _ _ _ _ F₂ _ _ _ _ _ e f
  set c := dx k F₂ (e (algebraMap (RatFunc k) F₁ RatFunc.X)) with hc
  let D : Derivation k F₁ F₁ :=
    Derivation.mk' (e.symm.toLinearMap ∘ₗ (dx k F₂).toLinearMap ∘ₗ e.toLinearMap) (by
      intro a b
      show e.symm (dx k F₂ (e (a * b))) = a • e.symm (dx k F₂ (e b)) + b • e.symm (dx k F₂ (e a))
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add,
        map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply])
  have hD : ∀ f, D f = e.symm (dx k F₂ (e f)) := fun f => rfl
  let D' : Derivation k F₁ F₁ := D - e.symm c • dx k F₁ + dx k F₁
  have hD'f : ∀ f, D' f = D f - e.symm c * dx k F₁ f + dx k F₁ f := fun f => rfl
  have hD' : ExtendsRatFuncDeriv D' := by
    intro g
    rw [hD'f, derivation_ratFunc_eq_ratDeriv_mul D g, extendsRatFuncDeriv_dx g, hD (algebraMap (RatFunc k) F₁ RatFunc.X)]
    ring
  have heq := (existsUniqueExtendsRatFuncDeriv_thm (k := k) (F := F₁)).unique hD' extendsRatFuncDeriv_dx
  have hf : D f = e.symm c * dx k F₁ f := by
    have h1 : D' f = dx k F₁ f := by rw [heq]
    rw [hD'f] at h1
    linear_combination h1
  have h2 := congrArg e hf
  rw [hD, AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.apply_symm_apply] at h2
  rw [h2, mul_comm]

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
