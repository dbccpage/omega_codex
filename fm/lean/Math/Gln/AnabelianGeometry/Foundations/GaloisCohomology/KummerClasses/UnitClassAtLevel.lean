import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.FiniteLevel
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.Injectivity

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

variable {p : ℕ} {F : Type} [Field F] {c : F} {ka K' : Type} [Field ka] [Field K'] [Algebra ka K']
  {th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)} {j : Cl (RatFunc F) → Cl K'}
  {S : Set (ValuationSubring K')}

theorem galois_ratio_div_algebraMap {β : Cl K'} {H : K'} (hH : H ≠ 0) (g : GK K') :
    g (β / algebraMap K' (Cl K') H) / (β / algebraMap K' (Cl K') H) = g β / β := by
  have hH' : algebraMap K' (Cl K') H ≠ 0 := by simpa using hH
  rw [map_div₀, AlgEquiv.commutes, div_div_div_cancel_right₀ hH']

theorem exists_sUnit_class_for_all_roots (hK : KummerCocycleUnramifiedOff) [Finite ka] [CharP K' p]
    (X : KummerClassSetting p c ka K' th j S) {m : ℕ} (hm : 1 ≤ m)
    (hPic : ∀ k : ℕ, 1 ≤ k → ∀ b : K', b ≠ 0 →
      (∀ v ∈ PlacesOverSubfield (K := K') ka, v ∉ S → ∃ t : K', t ≠ 0 ∧ v.valuation b = v.valuation t ^ (m * k)) →
      ∃ s g : K', IsUnitOffPlaces (ka := ka) S s ∧ g ≠ 0 ∧ b = s * g ^ k)
    {r : ℕ} {u : Fin r → K'} (hu : ∀ i, IsUnitOffPlaces (ka := ka) S (u i))
    (hdec : ∀ s, IsUnitOffPlaces (ka := ka) S s → ∃ (z : ka) (a : Fin r → ℤ),
      s = algebraMap ka K' z * ∏ i, u i ^ a i)
    {d : ℕ} (hd : 1 ≤ d) (hq : Nat.card ka = p ^ d)
    {rr : RatFunc F} (hrr : rr ≠ 0)
    (hroot : ∀ N : ℕ, 1 ≤ N → ¬ p ∣ N → ∃ y : MaximalSolvablePrimeToPExtension₂ p c, y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) rr)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (z : ka) (a : Fin r → ℤ), z ≠ 0 ∧ ∀ y : MaximalSolvablePrimeToPExtension₂ p c,
      y ^ (Nat.card ka ^ n - 1) = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) rr →
      ∃ β : Cl K', β ^ (Nat.card ka ^ n - 1) =
        algebraMap K' (Cl K') (algebraMap ka K' z * ∏ i, u i ^ a i) ∧
        ∀ g, actionRatioCocycle th j y g = g β / β := by
  have hp := X.hp
  have hq2 : 2 ≤ Nat.card ka := by
    rw [hq]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hN1 : 1 ≤ Nat.card ka ^ n - 1 := one_le_pow_sub_one hq2 hn
  have hpN : ¬ p ∣ Nat.card ka ^ n - 1 := by rw [hq]; exact not_dvd_pow_pow_sub_one hp hd hn
  obtain ⟨y0, hy0⟩ := hroot _ hN1 hpN
  obtain ⟨b, β0, hb0, hβ0, hc0, -⟩ := exists_kummer_rep_actionRatioCocycle hK X hN1 hpN hy0 hrr
  obtain ⟨z, a, H, hH, hb⟩ := kummerLevel_lvl hK fixedRootMemBaseField_holds X hm hPic hu hdec hd hq hrr hroot hn hy0 hb0
    hβ0 hc0
  have hz : z ≠ 0 := by
    rintro rfl; rw [map_zero, zero_mul, zero_mul] at hb; exact hb0 hb
  refine ⟨z, a, hz, fun y hy => ?_⟩
  obtain ⟨β1, hβ1, hc1⟩ := exists_root_eq_actionRatioCocycle X hN1 hpN hy0 hy hrr hβ0 hc0
  refine ⟨β1 / algebraMap K' (Cl K') H, ?_, fun g => by rw [hc1 g, galois_ratio_div_algebraMap hH]⟩
  have hH' : algebraMap K' (Cl K') H ^ (Nat.card ka ^ n - 1) ≠ 0 :=
    pow_ne_zero _ (by simpa using hH)
  rw [div_pow, hβ1, hb, map_mul, map_pow, mul_div_cancel_right₀ _ hH']

end KummerReductionSourceData
end G
end PadicSections
