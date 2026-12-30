import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem algebraMap_polynomial_eq_aeval_X (p : k[X]) :
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) = aeval (algebraMap (RatFunc k) F RatFunc.X) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X, map_mul, map_pow,
      aeval_C, aeval_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]

theorem ratDeriv_X_eq_one : ratDeriv (RatFunc.X : RatFunc k) = 1 := by
  unfold ratDeriv
  rw [RatFunc.num_X, RatFunc.denom_X]
  simp

section
variable {F' : Type} [Field F'] [Algebra F F'] [Algebra k F'] [IsScalarTower k F F']

theorem derivation_eq_zero_of_apply_X_eq_zero (D : Derivation k F F') (hx : D (algebraMap (RatFunc k) F RatFunc.X) = 0) (a : F) : D a = 0 := by
  have hpoly : ∀ p : k[X], D (aeval (algebraMap (RatFunc k) F RatFunc.X) p) = 0 := fun p => by
    rw [Derivation.map_aeval, hx, smul_zero]
  have hrat : ∀ g : RatFunc k, D (algebraMap (RatFunc k) F g) = 0 := fun g => by
    rw [← RatFunc.num_div_denom g, map_div₀, algebraMap_polynomial_eq_aeval_X, algebraMap_polynomial_eq_aeval_X, Derivation.leibniz_div, hpoly, hpoly]
    simp
  have hint : IsIntegral (RatFunc k) a := Algebra.IsIntegral.isIntegral a
  have key : ∀ q : (RatFunc k)[X], D (aeval a q) = aeval a (derivative q) • D a := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Derivation.map_add, hp, hq, derivative_add, map_add, add_smul]
    | monomial n c =>
      rw [aeval_monomial, derivative_monomial, aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, hrat,
        smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul]
      congr 1
      simp only [map_mul, map_natCast]
  have h0 := key (minpoly (RatFunc k) a)
  rw [minpoly.aeval, Derivation.map_zero] at h0
  have hne : aeval a (derivative (minpoly (RatFunc k) a)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable (RatFunc k) a).aeval_derivative_ne_zero (minpoly.aeval _ _)
  exact (smul_eq_zero.mp h0.symm).resolve_left hne

variable [Algebra (RatFunc k) F'] [FiniteDimensional (RatFunc k) F'] [IsScalarTower k (RatFunc k) F']

theorem dx_algebraMap_chain_rule (a : F) : dx k F' (algebraMap F F' a) =
    algebraMap F F' (dx k F a) * dx k F' (algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X)) := by
  set c := dx k F' (algebraMap F F' (algebraMap (RatFunc k) F RatFunc.X))
  let D : Derivation k F F' := (dx k F').compAlgebraMap F - (LinearMap.toSpanSingleton F F' c).compDer (dx k F)
  have hD : ∀ b : F, D b = dx k F' (algebraMap F F' b) - algebraMap F F' (dx k F b) * c := fun b => by
    simp [D, Algebra.smul_def]
  have hx : dx k F (algebraMap (RatFunc k) F RatFunc.X) = 1 := by
    rw [extendsRatFuncDeriv_dx, ratDeriv_X_eq_one, map_one]
  have := derivation_eq_zero_of_apply_X_eq_zero D (by rw [hD, hx, map_one, one_mul, sub_self]) a
  rw [hD, sub_eq_zero] at this
  exact this
end

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
