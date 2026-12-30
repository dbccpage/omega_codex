import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.CocycleContinuous

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

variable {p : ℕ} {F : Type} [Field F] {c : F} {K' : Type} [Field K']
  {th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)} {j : Cl (RatFunc F) → Cl K'}

theorem cocycleTwist_inv {C D : Type} [Field C] [Field D] {j : Cl C → Cl D} (hj : ConstIso p j)
    {x : Cl C} (hx : x ∈ kSet (K := C) p) (hxi : x⁻¹ ∈ kSet (K := C) p) (h0 : x ≠ 0) :
    j x⁻¹ = (j x)⁻¹ := by
  have := (hj.2.2 _ hx _ hxi).2
  rw [mul_inv_cancel₀ h0, hj.2.1] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

theorem cocycleTwist_twist (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) (hpN : ¬ p ∣ N) (hj : ConstIso p j)
    (hj3 : ∀ g (x : MaximalSolvablePrimeToPExtension₂ p c), (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → j (th g x) = g (j x))
    {y ζ : MaximalSolvablePrimeToPExtension₂ p c} {r : RatFunc F} (hy : y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r) (hr : r ≠ 0)
    (hz : ζ ^ N = 1) (g : GK K') :
    actionRatioCocycle th j (ζ * y) g =
      g (j (ζ : Cl (RatFunc F))) / j (ζ : Cl (RatFunc F)) * actionRatioCocycle th j y g := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hy
    exact hr ((map_eq_zero_iff _ (algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c)).injective).1 hy.symm)
  have hz0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hz; exact zero_ne_one hz
  have hgz : th g ζ ^ N = 1 := by rw [← map_pow, hz, map_one]
  have hzi : ζ⁻¹ ^ N = 1 := by rw [inv_pow, hz, inv_one]
  have hq : (th g ζ * ζ⁻¹) ^ N = 1 := by rw [mul_pow, hgz, hzi, one_mul]
  have hrho := actionRatio_pow th hy hr g
  have e1 : actionRatio th y (g) * (th g ζ * ζ⁻¹) = actionRatio th (ζ * y) g := by
    simp only [actionRatio, map_mul]
    field_simp
  have k1 := coe_pow_mem_constants_of_pow_eq_one (F := F) hp hN hpN hq 1
  have k2 := coe_pow_mem_constants_of_pow_eq_one (F := F) hp hN hpN hrho 1
  have k3 := coe_pow_mem_constants_of_pow_eq_one (F := F) hp hN hpN hgz 1
  have k4 := coe_pow_mem_constants_of_pow_eq_one (F := F) hp hN hpN hzi 1
  have k5 := coe_pow_mem_constants_of_pow_eq_one (F := F) hp hN hpN hz 1
  simp only [pow_one] at k1 k2 k3 k4 k5
  rw [actionRatioCocycle, ← e1, MulMemClass.coe_mul, (hj.2.2 _ k2 _ k1).2, MulMemClass.coe_mul,
    (hj.2.2 _ k3 _ k4).2, hj3 g _ k5]
  have k6 : ((ζ⁻¹ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) = (ζ : Cl (RatFunc F))⁻¹ := by simp
  rw [k6] at k4 ⊢
  rw [cocycleTwist_inv hj k5 k4 (by simpa using hz0), actionRatioCocycle, div_eq_mul_inv, mul_comm]

theorem actionRatioCocycle_pow (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) (hpN : ¬ p ∣ N) (hj : ConstIso p j)
    {y : MaximalSolvablePrimeToPExtension₂ p c} {r : RatFunc F} (hy : y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) r) (hr : r ≠ 0)
    (M : ℕ) (g : GK K') : actionRatioCocycle th j (y ^ M) g = actionRatioCocycle th j y g ^ M := by
  have hrho := actionRatio_pow th hy hr g
  have e1 : actionRatio th (y ^ M) g = actionRatio th y g ^ M := by
    simp only [actionRatio, map_pow, div_pow]
  rw [actionRatioCocycle, e1, SubmonoidClass.coe_pow, constIso_map_pow_of_pow_mem hj (coe_pow_mem_constants_of_pow_eq_one hp hN hpN hrho), actionRatioCocycle]

end KummerReductionSourceData
end G
end PadicSections
