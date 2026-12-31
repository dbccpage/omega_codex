import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.DifferenceAndNorm

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F]

def co_T (x : F) : Module.End (ZMod p) (F → ZMod p) where
  toFun f := fun y => f (x * y * x⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem co_T_pow (x : F) (k : ℕ) (f : F → ZMod p) (y : F) :
    ((co_T p x) ^ k) f y = f (x ^ k * y * (x ^ k)⁻¹) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    show ((co_T p x ^ k) f) (x * y * x⁻¹) = _
    rw [ih]
    congr 1
    group

theorem conjugationDifferenceMod_iterate [TopologicalSpace F] [IsTopologicalGroup F] (x : F) (k : ℕ) (f : F → ZMod p) :
    (conjugationDifferenceMod p x)^[k] f = ((co_T p x - 1) ^ k) f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply]
    funext y
    simp [conjugationDifferenceMod, co_T]

theorem conjugationDifferenceMod_iterate_prime [TopologicalSpace F] [IsTopologicalGroup F] {W : Subgroup F} (f : F → ZMod p)
    (hf : ∀ y ∈ W, ∀ z ∈ W, f (y * z) = f y + f z) {x : F} (hxp : x ^ p ∈ W) {y : F} (hy : y ∈ W) :
    (conjugationDifferenceMod p x)^[p] f y = 0 := by
  rw [conjugationDifferenceMod_iterate]
  have hpoly : ((Polynomial.X : Polynomial (ZMod p)) - 1) ^ p = Polynomial.X ^ p - 1 := by
    rw [sub_pow_char, one_pow]
  have := congrArg (Polynomial.aeval (co_T p x)) hpoly
  simp only [map_pow, map_sub, Polynomial.aeval_X, map_one] at this
  rw [this, LinearMap.sub_apply, Pi.sub_apply, co_T_pow, Module.End.one_apply]
  have h0 : f 1 = 0 := by
    have := hf 1 W.one_mem 1 W.one_mem
    rw [mul_one] at this; linear_combination -this
  have hinv : f (x ^ p)⁻¹ = - f (x ^ p) := by
    have := hf _ hxp _ (W.inv_mem hxp)
    rw [mul_inv_cancel, h0] at this; linear_combination -this
  rw [hf _ (W.mul_mem hxp hy) _ (W.inv_mem hxp), hf _ hxp _ hy, hinv]
  ring

end

end
end AbsoluteGrothendieck.UniformWeights.Core
