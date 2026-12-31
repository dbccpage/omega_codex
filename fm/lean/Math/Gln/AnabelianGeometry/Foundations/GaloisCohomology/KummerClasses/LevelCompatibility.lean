import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.UnitClassAtLevel

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

variable {p : ℕ} {F : Type} [Field F] {c : F} {ka K' : Type} [Field ka] [Field K'] [Algebra ka K']
  {th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)} {j : Cl (RatFunc F) → Cl K'}
  {S : Set (ValuationSubring K')}

theorem sUnit_classes_compatible_of_dvd [Finite ka] [CharP K' p] (X : KummerClassSetting p c ka K' th j S)
    {r : ℕ} {u : Fin r → K'} (hu : ∀ i, IsUnitOffPlaces (ka := ka) S (u i))
    (hdec : ∀ s, IsUnitOffPlaces (ka := ka) S s → ∃ (z : ka) (a : Fin r → ℤ),
      s = algebraMap ka K' z * ∏ i, u i ^ a i)
    (hind : ∀ (z : ka) (a : Fin r → ℤ), algebraMap ka K' z * ∏ i, u i ^ a i = 1 → a = 0)
    {d : ℕ} (hd : 1 ≤ d) (hq : Nat.card ka = p ^ d)
    {rr : RatFunc F} (hrr : rr ≠ 0)
    (hroot : ∀ N : ℕ, 1 ≤ N → ¬ p ∣ N → ∃ y : MaximalSolvablePrimeToPExtension₂ p c, y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) rr)
    {m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hmn : m ∣ n) {zm zn : ka} {am an : Fin r → ℤ}
    (hzm : zm ≠ 0) (hzn : zn ≠ 0)
    (Pm : ∀ y : MaximalSolvablePrimeToPExtension₂ p c, y ^ (Nat.card ka ^ m - 1) = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) rr →
      ∃ β : Cl K', β ^ (Nat.card ka ^ m - 1) =
        algebraMap K' (Cl K') (algebraMap ka K' zm * ∏ i, u i ^ am i) ∧
        ∀ g, actionRatioCocycle th j y g = g β / β)
    (Pn : ∀ y : MaximalSolvablePrimeToPExtension₂ p c, y ^ (Nat.card ka ^ n - 1) = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) rr →
      ∃ β : Cl K', β ^ (Nat.card ka ^ n - 1) =
        algebraMap K' (Cl K') (algebraMap ka K' zn * ∏ i, u i ^ an i) ∧
        ∀ g, actionRatioCocycle th j y g = g β / β) :
    zm = zn ∧ ∃ bb : Fin r → ℤ, ∀ i, am i - an i = ((Nat.card ka ^ m - 1 : ℕ) : ℤ) * bb i := by
  have hp := X.hp
  have hu0 : ∀ i, u i ≠ 0 := fun i => (hu i).1
  have hq2 : 2 ≤ Nat.card ka := by
    rw [hq]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hNm : 1 ≤ Nat.card ka ^ m - 1 := one_le_pow_sub_one hq2 hm1
  have hpNm : ¬ p ∣ Nat.card ka ^ m - 1 := by rw [hq]; exact not_dvd_pow_pow_sub_one hp hd hm1
  have hNn : 1 ≤ Nat.card ka ^ n - 1 := one_le_pow_sub_one hq2 hn1
  have hpNn : ¬ p ∣ Nat.card ka ^ n - 1 := by rw [hq]; exact not_dvd_pow_pow_sub_one hp hd hn1
  obtain ⟨M, hM⟩ := pow_sub_one_dvd_pow_sub_one_of_dvd₂ (Nat.card ka) hmn
  obtain ⟨yn, hyn⟩ := hroot _ hNn hpNn
  obtain ⟨βn, hβn, hcn⟩ := Pn yn hyn
  have hyM : (yn ^ M) ^ (Nat.card ka ^ m - 1) = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) rr := by
    rw [← pow_mul, mul_comm, ← hM, hyn]
  have hβM : (βn ^ M) ^ (Nat.card ka ^ m - 1) =
      algebraMap K' (Cl K') (algebraMap ka K' zn * ∏ i, u i ^ an i) := by
    rw [← pow_mul, mul_comm, ← hM, hβn]
  have hcM : ∀ g, actionRatioCocycle th j (yn ^ M) g = g (βn ^ M) / βn ^ M := by
    intro g
    rw [actionRatioCocycle_pow hp hNn hpNn X.hj hyn hrr M g, hcn g, map_pow, div_pow]
  obtain ⟨βm, hβm, hcm⟩ := Pm _ hyM
  have hP0 : ∀ (z : ka) (a : Fin r → ℤ), z ≠ 0 → algebraMap ka K' z * ∏ i, u i ^ a i ≠ 0 :=
    fun z a hz => mul_ne_zero (by simpa using hz)
      (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu0 i))
  obtain ⟨γ, hγ0, hγ⟩ := exists_eq_mul_pow_of_cocycle_eq fixedRootMemBaseField_holds hp hNm hpNm (hP0 zm am hzm) (hP0 zn an hzn) hβm hβM
    (one_pow _) (fun g => by rw [← hcm g, one_mul, ← hcM g])
  have hkey : algebraMap ka K' (zm * zn⁻¹) * ∏ i, u i ^ (am i - an i) =
      γ ^ (Nat.card ka ^ m - 1) := by
    rw [← prod_zpow_div_eq_prod_zpow_sub hu0]
    calc algebraMap ka K' (zm * zn⁻¹) * ((∏ i, u i ^ am i) / ∏ i, u i ^ an i)
        = (algebraMap ka K' zm * ∏ i, u i ^ am i) / (algebraMap ka K' zn * ∏ i, u i ^ an i) := by
          have h1 : algebraMap ka K' zn ≠ 0 := by simpa using hzn
          have h2 : (∏ i, u i ^ an i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu0 i)
          rw [map_mul, map_inv₀]
          field_simp
      _ = γ ^ (Nat.card ka ^ m - 1) := by rw [hγ, mul_div_cancel_left₀ _ (hP0 zn an hzn)]
  have hq1 : Nat.card ka - 1 ∣ Nat.card ka ^ m - 1 := by
    simpa using pow_sub_one_dvd_pow_sub_one_of_dvd₂ (Nat.card ka) (one_dvd m)
  obtain ⟨h1, bb, hbb⟩ := sUnitProd_modN hu hdec hind hNm hq1 hγ0 hkey
  exact ⟨(mul_inv_eq_one₀ hzn).1 h1, bb, hbb⟩

end KummerReductionSourceData
end G
end PadicSections
