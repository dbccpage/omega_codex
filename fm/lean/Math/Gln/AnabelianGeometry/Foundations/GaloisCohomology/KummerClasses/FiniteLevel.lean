import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.StandingHypotheses
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.UnitsModPowers
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerClasses.PrimePowerInverse

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

variable {p : ℕ} {F : Type} [Field F] {c : F} {ka K' : Type} [Field ka] [Field K'] [Algebra ka K']
  {th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)} {j : Cl (RatFunc F) → Cl K'}
  {S : Set (ValuationSubring K')}

theorem eq_pow_mul_div_pow_of_pow_eq {b s G : K'} (hb : b ≠ 0) {e t0 k0 N : ℕ} (he : e * t0 = 1 + N * k0)
    (h : b ^ e = s * G ^ N) : b = s ^ t0 * (G ^ t0 / b ^ k0) ^ N := by
  have h1 : b ^ (e * t0) = b * (b ^ k0) ^ N := by rw [he, pow_add, pow_one, ← pow_mul, mul_comm N]
  have h2 : b ^ (e * t0) = s ^ t0 * (G ^ t0) ^ N := by
    rw [pow_mul, h, mul_pow, ← pow_mul, ← pow_mul, mul_comm N t0]
  have hbk : (b ^ k0) ^ N ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hb)
  rw [div_pow, ← mul_div_assoc, eq_div_iff hbk, ← h1, h2]

theorem kummerLevel_lvl (hK : KummerCocycleUnramifiedOff) (hI : FixedRootMemBaseField) [Finite ka] [CharP K' p]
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
    {n : ℕ} (hn : 1 ≤ n) {y0 : MaximalSolvablePrimeToPExtension₂ p c}
    (hy0 : y0 ^ (Nat.card ka ^ n - 1) = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) rr) {b : K'} {β : Cl K'}
    (hb0 : b ≠ 0) (hβ : β ^ (Nat.card ka ^ n - 1) = algebraMap K' (Cl K') b)
    (hc : ∀ g, actionRatioCocycle th j y0 g = g β / β) :
    ∃ (z : ka) (a : Fin r → ℤ) (H : K'), H ≠ 0 ∧
      b = algebraMap ka K' z * (∏ i, u i ^ a i) * H ^ (Nat.card ka ^ n - 1) := by
  have hp := X.hp
  set q := Nat.card ka with hqdef
  set N := q ^ n - 1 with hNdef
  have hq2 : 2 ≤ q := by
    rw [hq]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hN1 : 1 ≤ N := one_le_pow_sub_one hq2 hn
  have hpN : ¬ p ∣ N := by rw [hNdef, hq]; exact not_dvd_pow_pow_sub_one hp hd hn
  obtain ⟨ea, h, hph, hmh⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p hp.ne_one
  have hh1 : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0, mul_zero] at hmh; omega
    · exact h0
  have hcop : Nat.Coprime q (h * N) := by rw [hq]; exact coprime_prime_pow_mul_of_not_dvd hp hph hpN
  obtain ⟨t, ht1, htd⟩ := exists_mul_pow_sub_one_dvd (by omega) hh1 hN1 hcop
  set N' := q ^ (n * t) - 1 with hN'def
  have hnt : 1 ≤ n * t := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hN'1 : 1 ≤ N' := one_le_pow_sub_one hq2 hnt
  have hpN' : ¬ p ∣ N' := by rw [hN'def, hq]; exact not_dvd_pow_pow_sub_one hp hd hnt
  obtain ⟨L, hL⟩ := htd
  obtain ⟨y', hy'⟩ := hroot N' hN'1 hpN'
  obtain ⟨b', β', hb'0, hβ', hc', hv'⟩ := exists_kummer_rep_actionRatioCocycle hK X hN'1 hpN' hy' hrr
  set M := h * L with hM
  have hNM : N' = N * M := by rw [hL, hM]; ring
  have hyM : (y' ^ M) ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) rr := by
    rw [← pow_mul, mul_comm, ← hNM, hy']
  have hβM : (β' ^ M) ^ N = algebraMap K' (Cl K') b' := by
    rw [← pow_mul, mul_comm, ← hNM, hβ']
  have hcM : ∀ g, actionRatioCocycle th j (y' ^ M) g = g (β' ^ M) / β' ^ M := by
    intro g
    rw [actionRatioCocycle_pow hp hN'1 hpN' X.hj hy' hrr M g, hc' g, map_pow, div_pow]
  obtain ⟨β1, hβ1, hc1⟩ := exists_root_eq_actionRatioCocycle X hN1 hpN hy0 hyM hrr hβ hc
  obtain ⟨γ, hγ0, hγ⟩ := exists_eq_mul_pow_of_cocycle_eq hI hp hN1 hpN hb0 hb'0 hβ1 hβM (one_pow N)
    (fun g => by rw [← hc1 g, one_mul, ← hcM g])
  have hk1 : 1 ≤ N * L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0, mul_zero] at hL; omega
    · exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hpow0 : b' ^ (p ^ ea) ≠ 0 := pow_ne_zero _ hb'0
  obtain ⟨s, g, hs, hg0, hsg⟩ := hPic (N * L) hk1 _ hpow0 (by
    intro v hv hvS
    obtain ⟨t', ht'0, ht'⟩ := hv' v hv hvS
    refine ⟨t', ht'0, ?_⟩
    rw [map_pow, ht', ← pow_mul, hmh, hL]
    congr 1
    ring)
  have hbpow : b ^ (p ^ ea) = s * (g ^ L * γ ^ (p ^ ea)) ^ N := by
    rw [hγ, mul_pow, hsg, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, mul_comm L N,
      mul_comm (p ^ ea) N]
  obtain ⟨t0, k0, htk⟩ := exists_prime_pow_mul_eq_one_add (a := ea) hp hpN hN1
  have hfin := eq_pow_mul_div_pow_of_pow_eq hb0 htk hbpow
  obtain ⟨z, a, hza⟩ := hdec s hs
  have hu0 : ∀ i, u i ≠ 0 := fun i => (hu i).1
  refine ⟨z ^ t0, fun i => (t0 : ℤ) * a i, (g ^ L * γ ^ p ^ ea) ^ t0 / b ^ k0, ?_, ?_⟩
  · exact div_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ hγ0)))
      (pow_ne_zero _ hb0)
  · nth_rewrite 1 [hfin]
    rw [hza, mul_pow, ← map_pow, prod_zpow_pow_eq_prod_zpow_mul]

end KummerReductionSourceData
end G
end PadicSections
