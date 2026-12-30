import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.UnitClassAtLevel

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

variable {p : ℕ} {F : Type} [Field F] {c : F} {ka K' : Type} [Field ka] [Field K'] [Algebra ka K']
  {th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)} {j : Cl (RatFunc F) → Cl K'}

theorem prod_zpow_eq_prod_val_mul_pow {r : ℕ} {u : Fin r → K'} (hu0 : ∀ i, u i ≠ 0) {N : ℕ} [NeZero N]
    (a : Fin r → ℤ) :
    ∏ i, u i ^ a i = (∏ i, u i ^ ((a i : ZMod N)).val) * (∏ i, u i ^ (a i / (N : ℤ))) ^ N := by
  rw [prod_zpow_pow_eq_prod_zpow_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_add₀ (hu0 i), ZMod.val_intCast, Int.emod_add_mul_ediv]

theorem exists_rootOfUnity_actionRatioCocycle_eq {y : MaximalSolvablePrimeToPExtension₂ p c} {r : ℕ} {u : Fin r → K'} (hu0 : ∀ i, u i ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    {z : ka} (hz : z ≠ 0) {a : Fin r → ℤ} {β : Cl K'}
    (hβ : β ^ N = algebraMap K' (Cl K') (algebraMap ka K' z * ∏ i, u i ^ a i))
    (hc : ∀ g, actionRatioCocycle th j y g = g β / β) {y' : Cl K'}
    (hy' : y' ^ N = algebraMap K' (Cl K')
      (algebraMap ka K' z * ∏ i, u i ^ ((a i : ZMod N)).val)) :
    ∃ ze : Cl K', ze ^ N = 1 ∧ ∀ g : GK K', actionRatioCocycle th j y g = g (ze * y') / (ze * y') := by
  have : NeZero N := ⟨by omega⟩
  set Q := ∏ i, u i ^ (a i / (N : ℤ)) with hQ
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu0 i)
  set se := algebraMap ka K' z * ∏ i, u i ^ ((a i : ZMod N)).val with hse
  have hse0 : se ≠ 0 := mul_ne_zero (by simpa using hz)
    (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hu0 i))
  have hsplit : algebraMap ka K' z * ∏ i, u i ^ a i = se * Q ^ N := by
    rw [prod_zpow_eq_prod_val_mul_pow hu0 (N := N) a, hse, mul_assoc]
  have hQ' : algebraMap K' (Cl K') Q ≠ 0 := by simpa using hQ0
  set δ := β / algebraMap K' (Cl K') Q with hδ
  have hδN : δ ^ N = algebraMap K' (Cl K') se := by
    rw [hδ, div_pow, hβ, hsplit, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ hQ')]
  have hy'0 : y' ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hy'
    exact hse0 ((map_eq_zero_iff _ (algebraMap K' (Cl K')).injective).1 hy'.symm)
  refine ⟨δ / y', ?_, fun g => ?_⟩
  · rw [div_pow, hδN, hy', div_self (by simpa using hse0)]
  · rw [div_mul_cancel₀ _ hy'0, hδ, galois_ratio_div_algebraMap hQ0, hc g]

end KummerReductionSourceData
end G
end PadicSections
