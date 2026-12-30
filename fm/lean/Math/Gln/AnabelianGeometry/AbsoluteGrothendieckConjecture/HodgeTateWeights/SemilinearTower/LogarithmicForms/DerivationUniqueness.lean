import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.MobiusDerivation

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section

open Polynomial
variable {k : Type} [Field k] [CharZero k] {M : Type} [Field M] [Algebra (RatFunc k) M] [Algebra k M]
  [IsScalarTower k (RatFunc k) M] [FiniteDimensional (RatFunc k) M] {C : Type} [Field C]

theorem derivation_along_eq_zero_of_apply_X_eq_zero (φ : M →+* C) (E : M → C) (ha : ∀ a b, E (a + b) = E a + E b)
    (hm : ∀ a b, E (a * b) = φ a * E b + φ b * E a) (hc : ∀ c : k, E (algebraMap k M c) = 0)
    (hx : E (algebraMap (RatFunc k) M RatFunc.X) = 0) (z : M) : E z = 0 := by
  have h1 : E 1 = 0 := by simpa using hc 1
  have hpw : ∀ (y : M) (n : ℕ), E (y ^ (n + 1)) = φ ((n + 1 : ℕ) * y ^ n) * E y := by
    intro y n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, hm, ih]; simp only [map_mul, map_pow, map_natCast]; push_cast; ring
  have hp : ∀ q : k[X], E (algebraMap (RatFunc k) M (algebraMap k[X] (RatFunc k) q)) = 0 := by
    intro q
    rw [algebraMap_algebraMap_polynomial_eq_aeval_X]
    induction q using Polynomial.induction_on' with
    | add a b h1 h2 => rw [map_add, ha, h1, h2, add_zero]
    | monomial n c =>
      rw [aeval_monomial, hm, hc]
      cases n with
      | zero => simp [h1]
      | succ n => rw [hpw, hx]; simp
  have hr : ∀ r : RatFunc k, E (algebraMap (RatFunc k) M r) = 0 := by
    intro r
    have hd : algebraMap k[X] (RatFunc k) r.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 r.denom_ne_zero
    have e : r * algebraMap k[X] (RatFunc k) r.denom = algebraMap k[X] (RatFunc k) r.num := by
      conv_lhs => rw [← RatFunc.num_div_denom r]
      rw [RatFunc.num_div_denom, ← eq_div_iff hd, RatFunc.num_div_denom]
    have := hp r.num
    rw [← e, map_mul, hm, hp, mul_zero, zero_add, mul_eq_zero] at this
    exact this.resolve_left ((_root_.map_ne_zero φ).2 ((_root_.map_ne_zero _).2 hd))
  have hq : ∀ q : (RatFunc k)[X], E (aeval z q) = φ (aeval z (derivative q)) * E z := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b h1 h2 => rw [map_add, ha, h1, h2, map_add, map_add, map_add, add_mul]
    | monomial n c =>
      rw [aeval_monomial, hm, hr, derivative_monomial, aeval_monomial]
      cases n with
      | zero => simp [h1]
      | succ n => rw [hpw]; simp only [map_mul, map_pow, map_natCast, Nat.add_sub_cancel]; ring
  have h0 : E 0 = 0 := by simpa using hc 0
  have := hq (minpoly (RatFunc k) z)
  rw [minpoly.aeval, h0] at this
  have hs : (minpoly (RatFunc k) z).Separable := Algebra.IsSeparable.isSeparable (RatFunc k) z
  exact (mul_eq_zero.1 this.symm).resolve_left
    ((_root_.map_ne_zero φ).2 (hs.aeval_derivative_ne_zero (minpoly.aeval _ _)))

theorem dx_algebraMap_X : dx k M (algebraMap (RatFunc k) M RatFunc.X) = 1 := by
  have := extendsRatFuncDeriv_dx (k := k) (F := M) RatFunc.X
  rwa [ratDeriv_X, map_one] at this

theorem derivation_along_chain_rule (φ : M →+* C) (D : C → C) (ha : ∀ a b, D (φ a + φ b) = D (φ a) + D (φ b))
    (hm : ∀ a b, D (φ a * φ b) = φ a * D (φ b) + φ b * D (φ a)) (hc : ∀ c : k, D (φ (algebraMap k M c)) = 0)
    (z : M) : D (φ z) = φ (dx k M z) * D (φ (algebraMap (RatFunc k) M RatFunc.X)) := by
  refine sub_eq_zero.1 (derivation_along_eq_zero_of_apply_X_eq_zero (k := k) φ
    (fun z => D (φ z) - φ (dx k M z) * D (φ (algebraMap (RatFunc k) M RatFunc.X))) ?_ ?_ ?_ ?_ z)
  · intro a b; simp only [map_add, ha]; ring
  · intro a b; simp only [map_mul, hm, Derivation.leibniz, smul_eq_mul, map_add]; ring
  · intro c; simp [hc]
  · simp [dx_algebraMap_X]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
