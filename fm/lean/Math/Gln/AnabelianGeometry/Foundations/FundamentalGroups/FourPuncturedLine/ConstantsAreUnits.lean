import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.GroupStatement

noncomputable section

namespace PadicSections
namespace G
namespace RootOfUnityValuation

open IntermediateField HE

theorem rootOfUnity_and_sub_one_frobenius_fixed {L : Type} [Field L] (p : ℕ) (hp : p.Prime) [CharP L p] (N : ℕ) (hN : 1 ≤ N)
    (hpN : ¬ p ∣ N) (ζ : L) (hζ : ζ ^ N = 1) :
    ∃ n : ℕ, 1 ≤ n ∧ ζ ^ (p ^ n) = ζ ∧ (ζ - 1) ^ (p ^ n) = ζ - 1 := by
  have hcop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpN
  have hmod := Nat.ModEq.pow_totient hcop
  have h1 : 1 ≤ p ^ Nat.totient N := Nat.one_le_pow _ _ hp.pos
  have hdvd : N ∣ p ^ Nat.totient N - 1 := (Nat.modEq_iff_dvd' h1).mp hmod.symm
  obtain ⟨m, hm⟩ := hdvd
  have hz : ζ ^ (p ^ Nat.totient N) = ζ := by
    have : p ^ Nat.totient N = N * m + 1 := by omega
    rw [this, pow_succ, pow_mul, hζ, one_pow, one_mul]
  refine ⟨Nat.totient N, Nat.totient_pos.mpr hN, hz, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [sub_pow_char_pow, hz, one_pow]

theorem val_root {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (m : ℕ) (hm : m ≠ 0)
    (h : a ^ m = 1) : a = 1 := by
  rcases lt_trichotomy a 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 hm))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hm))

theorem valuation_eq_one_of_mem_kSet {F : Type} [Field F] (p : ℕ) (hp : p.Prime) (w : ValuationSubring (Cl (RatFunc F)))
    (x : Cl (RatFunc F)) (hx : x ∈ kSet (K := RatFunc F) p) (h0 : x ≠ 0) : w.valuation x = 1 := by
  obtain ⟨n, hn, hxn⟩ := hx
  have h2 : 2 ≤ p ^ n := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
  have h3 : x ^ (p ^ n - 1) = 1 := by
    have : x ^ (p ^ n - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hxn, one_mul]
    exact mul_right_cancel₀ h0 this
  apply val_root _ (p ^ n - 1) (by omega)
  rw [← map_pow, h3, map_one]

end RootOfUnityValuation
end G
end PadicSections
