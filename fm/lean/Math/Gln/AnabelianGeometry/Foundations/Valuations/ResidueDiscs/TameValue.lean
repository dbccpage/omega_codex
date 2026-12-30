import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.PrincipalUnits
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.TameInertia
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

theorem tameInertiaValueGroup_holds : FrobeniusTraceConstantExtension.TameInertiaValueGroup := by
  intro k K _ _ _ _ hK Om _ _ _ O V hOV t ht x hx hin
  have : IsAlgClosed Om := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Om := IsAlgClosure.isAlgebraic
  set w := O.valuation (algebraMap K Om t) with hwdef
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ M : ℤ, O.valuation x ^ n = w ^ M := by
    obtain ⟨n, hn, c, hc, hnc⟩ :=
      PrincipalUnitsValuation.alg_val O hx (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
    obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base k K hK).2.2.1 c hc
    have hDV := hD V t ht
    have hcmp := fun a b => PadicSections.G.valuation_algebraMap_le_iff_of_comap_eq (L := K) (A := Om) hOV a b
    have hct : O.valuation (algebraMap K Om c) = O.valuation (algebraMap K Om (t ^ D V)) := by
      apply le_antisymm
      · exact (hcmp c (t ^ D V)).2 (by rw [map_zpow₀, hDV])
      · exact (hcmp (t ^ D V) c).2 (by rw [map_zpow₀, hDV])
    refine ⟨n, hn, D V, ?_⟩
    rw [hnc, hct, map_zpow₀, map_zpow₀]
  classical
  set n0 := Nat.find hex with hn0def
  obtain ⟨hn0, M0, hM0⟩ := Nat.find_spec hex
  have claim : ∀ {d : ℕ}, d.Prime → d ∣ n0 → d = ringChar k := by
    intro d hd hdn
    by_contra hne
    have hdk : (d : k) ≠ 0 := by
      intro h
      have h1 : ringChar k ∣ d := (ringChar.spec k d).1 h
      rcases (Nat.dvd_prime hd).1 h1 with h2 | h2
      · have h3 : ((1 : ℕ) : k) = 0 := (ringChar.spec k 1).2 (by rw [h2])
        rw [Nat.cast_one] at h3
        exact one_ne_zero h3
      · exact hne h2.symm
    obtain ⟨s, hs⟩ := hdn
    have hMd := TameInertiaPrimeToChar.key hK O V hOV t ht x hx hin d hd hdk s M0 (by rw [← hs]; exact hM0)
    obtain ⟨M', hM'⟩ := hMd
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, mul_zero] at hs; omega
      · exact h
    have hslt : s < n0 := by
      rw [hs]
      have := hd.two_le
      nlinarith
    have hsP : 0 < s ∧ ∃ M : ℤ, O.valuation x ^ s = w ^ M := by
      refine ⟨hs0, M', ?_⟩
      have e : (O.valuation x ^ s) ^ d = (w ^ M') ^ d := by
        rw [← pow_mul, mul_comm s d, ← hs, hM0, hM', mul_comm, zpow_mul, zpow_natCast]
      exact (pow_left_inj₀ zero_le zero_le hd.ne_zero).1 e
    exact Nat.find_min hex hslt hsP
  have hpow : n0 = ringChar k ^ n0.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd hn0.ne' claim
  exact ⟨M0, n0.primeFactorsList.length, by rw [← hpow]; exact hM0⟩

end G
end PadicSections
