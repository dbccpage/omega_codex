import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFieldStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors.FiniteSupport

namespace AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.TowerFormsPoints Polynomial
noncomputable section

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] (φ : M →+* Ω) (C L : Subfield Ω) (D : Ω → Ω)

def chainRuleDefect (a : M) : Ω := D (φ a) - φ (dx k M a) * D (φ (algebraMap (RatFunc k) M RatFunc.X))

variable {φ C L D}

theorem chainRuleDefect_add (hD : IsDer C L D) (hL : ∀ a, φ a ∈ L) (a b : M) :
    chainRuleDefect (k := k) φ D (a + b) = chainRuleDefect (k := k) φ D a + chainRuleDefect (k := k) φ D b := by
  unfold chainRuleDefect
  rw [map_add, (hD.1 _ (hL a) _ (hL b)).1, map_add, map_add]
  ring

theorem chainRuleDefect_mul (hD : IsDer C L D) (hL : ∀ a, φ a ∈ L) (a b : M) :
    chainRuleDefect (k := k) φ D (a * b) = φ a * chainRuleDefect (k := k) φ D b + φ b * chainRuleDefect (k := k) φ D a := by
  unfold chainRuleDefect
  rw [map_mul, (hD.1 _ (hL a) _ (hL b)).2, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
    map_mul, map_mul]
  ring

theorem chainRuleDefect_const (hD : IsDer C L D) (hC : ∀ c : k, φ (algebraMap k M c) ∈ C) (c : k) :
    chainRuleDefect (k := k) φ D (algebraMap k M c) = 0 := by
  unfold chainRuleDefect
  rw [hD.2.2 _ (hC c), Derivation.map_algebraMap, map_zero, zero_mul, sub_zero]

theorem chainRuleDefect_X : chainRuleDefect (k := k) φ D (algebraMap (RatFunc k) M RatFunc.X) = 0 := by
  unfold chainRuleDefect
  rw [dx_algebraMap_ratFunc_X, map_one, one_mul, sub_self]

theorem E_div (hD : IsDer C L D) (hL : ∀ a, φ a ∈ L) {a b : M} (hb : b ≠ 0)
    (ha : chainRuleDefect (k := k) φ D a = 0) (hb0 : chainRuleDefect (k := k) φ D b = 0) : chainRuleDefect (k := k) φ D (a / b) = 0 := by
  have h := chainRuleDefect_mul (k := k) hD hL (a / b) b
  rw [div_mul_cancel₀ a hb, ha, hb0, mul_zero, zero_add] at h
  have hφ : φ b ≠ 0 := (map_ne_zero φ).2 hb
  exact (mul_eq_zero.1 h.symm).resolve_left hφ

theorem E_poly (hD : IsDer C L D) (hC : ∀ c : k, φ (algebraMap k M c) ∈ C) (hL : ∀ a, φ a ∈ L)
    (q : k[X]) : chainRuleDefect (k := k) φ D (algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) q)) = 0 := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    exact chainRuleDefect_const hD hC c
  | add p q hp hq => rw [map_add, map_add, chainRuleDefect_add hD hL, hp, hq, add_zero]
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, chainRuleDefect_mul hD hL, h, RatFunc.algebraMap_X, chainRuleDefect_X]
    ring

theorem chainRuleDefect_ratFunc (hD : IsDer C L D) (hC : ∀ c : k, φ (algebraMap k M c) ∈ C) (hL : ∀ a, φ a ∈ L)
    (r : RatFunc k) : chainRuleDefect (k := k) φ D (algebraMap (RatFunc k) M r) = 0 := by
  induction r using RatFunc.induction_on with
  | f p q hq =>
    rw [map_div₀]
    refine E_div hD hL ?_ (E_poly hD hC hL p) (E_poly hD hC hL q)
    rw [Ne, map_eq_zero_iff _ (algebraMap (RatFunc k) M).injective]
    exact (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 hq

theorem E_aeval (hD : IsDer C L D) (hC : ∀ c : k, φ (algebraMap k M c) ∈ C) (hL : ∀ a, φ a ∈ L)
    (a : M) (P : (RatFunc k)[X]) :
    chainRuleDefect (k := k) φ D (aeval a P) = φ (aeval a (derivative P)) * chainRuleDefect (k := k) φ D a := by
  induction P using Polynomial.induction_on with
  | C r => rw [aeval_C, derivative_C, map_zero, map_zero, zero_mul, chainRuleDefect_ratFunc hD hC hL]
  | add p q hp hq => rw [map_add, chainRuleDefect_add hD hL, hp, hq, derivative_add, map_add, map_add]; ring
  | monomial n r h =>
    have e : Polynomial.C r * X ^ (n + 1) = Polynomial.C r * X ^ n * X := by rw [pow_succ, mul_assoc]
    have e2 : derivative (Polynomial.C r * X ^ n * X) = derivative (Polynomial.C r * X ^ n) * X +
        Polynomial.C r * X ^ n := by
      rw [derivative_mul (f := Polynomial.C r * X ^ n) (g := X), derivative_X, mul_one]
    rw [e, map_mul, chainRuleDefect_mul hD hL, h, aeval_X, e2]
    simp only [map_add, map_mul, aeval_X]
    ring

theorem chainRuleDefect_eq_zero (hD : IsDer C L D) (hC : ∀ c : k, φ (algebraMap k M c) ∈ C) (hL : ∀ a, φ a ∈ L)
    (a : M) : chainRuleDefect (k := k) φ D a = 0 := by
  have hi : IsIntegral (RatFunc k) a := Algebra.IsIntegral.isIntegral a
  have hs : (minpoly (RatFunc k) a).Separable := (minpoly.irreducible hi).separable
  have h0 := E_aeval (k := k) hD hC hL a (minpoly (RatFunc k) a)
  rw [minpoly.aeval] at h0
  have hz : chainRuleDefect (k := k) φ D 0 = 0 := by
    simpa using chainRuleDefect_const (k := k) hD hC 0
  rw [hz] at h0
  have hne : φ (aeval a (derivative (minpoly (RatFunc k) a))) ≠ 0 :=
    (map_ne_zero φ).2 (hs.aeval_derivative_ne_zero (minpoly.aeval _ _))
  exact (mul_eq_zero.1 h0.symm).resolve_left hne

end

theorem chainOfLevels_of_functionField (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    ChainStatement k M := by
  intro Ω _ φ C L D hD hC hL a
  have h := chainRuleDefect_eq_zero (k := k) hD hC hL a
  unfold chainRuleDefect at h
  exact sub_eq_zero.1 h

end
end AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
