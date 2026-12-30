import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.RootsOfUnityConstant

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

variable {p : ℕ} {F : Type} [Field F] {c : F} {K' : Type} [Field K']

def actionRatio (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) (y : MaximalSolvablePrimeToPExtension₂ p c) (g : GK K') : MaximalSolvablePrimeToPExtension₂ p c :=
  th g y / y

def actionRatioCocycle (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) (j : Cl (RatFunc F) → Cl K')
    (y : MaximalSolvablePrimeToPExtension₂ p c) (g : GK K') : Cl K' :=
  j ((actionRatio th y g : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F))

theorem constIso_map_pow_of_pow_mem {C D : Type} [Field C] [Field D] {j : Cl C → Cl D} (hj : ConstIso p j)
    {x : Cl C} (hx : ∀ k : ℕ, x ^ k ∈ kSet (K := C) p) (k : ℕ) : j (x ^ k) = j x ^ k := by
  induction k with
  | zero => simpa using hj.2.1
  | succ k ih =>
    rw [pow_succ, (hj.2.2 _ (hx k) _ (by simpa using hx 1)).2, ih, pow_succ]

theorem coe_pow_mem_constants_of_pow_eq_one (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) (hpN : ¬ p ∣ N) {x : MaximalSolvablePrimeToPExtension₂ p c}
    (hx : x ^ N = 1) (k : ℕ) : ((x : Cl (RatFunc F))) ^ k ∈ kSet (K := RatFunc F) p := by
  apply mem_constants_of_pow_eq_one hp hN hpN
  rw [← pow_mul, mul_comm, pow_mul]
  have : (x : Cl (RatFunc F)) ^ N = 1 := by
    rw [← SubmonoidClass.coe_pow, hx]; rfl
  rw [this, one_pow]

variable (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) {y : MaximalSolvablePrimeToPExtension₂ p c} {N : ℕ} {r : RatFunc F}

theorem actionRatio_pow (hy : y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r) (hr : r ≠ 0) (g : GK K') :
    actionRatio th y g ^ N = 1 := by
  have hr' : algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c)).injective]; exact hr
  rw [actionRatio, div_pow, ← map_pow, hy, AlgEquiv.commutes, div_self hr']

theorem actionRatio_mul (hy0 : y ≠ 0) (g h : GK K') :
    actionRatio th y (g * h) = th g (actionRatio th y h) * actionRatio th y g := by
  have h1 : th g y ≠ 0 := by
    intro h0; apply hy0; exact (map_eq_zero_iff _ (th g).injective).1 h0
  simp only [actionRatio, map_mul, AlgEquiv.mul_apply, map_div₀]
  field_simp

theorem actionRatio_one {g : GK K'} (hg : th g y = y) (hy0 : y ≠ 0) : actionRatio th y g = 1 := by
  rw [actionRatio, hg, div_self hy0]

end KummerReductionSourceData
end G
end PadicSections
