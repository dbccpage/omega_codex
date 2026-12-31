import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.FixedElementsStatement

noncomputable section

namespace PadicSections
namespace G
namespace ConstantFieldValuation

open HE

variable {K : Type} [Field K]

theorem cl_charP {ka : Type} [Field ka] [Algebra ka K] (p : ℕ) [CharP ka p] : CharP (Cl K) p := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  exact charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p

theorem val_const {p : ℕ} (hp : p.Prime) (u : ValuationSubring (Cl K)) {x : Cl K} {n : ℕ}
    (hn : 1 ≤ n) (hx : x ^ (p ^ n) = x) (h0 : x ≠ 0) : u.valuation x = 1 := by
  set v := u.valuation x with hv
  have hv0 : v ≠ 0 := by simpa [hv] using h0
  have hpn : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
  have hvv : v ^ (p ^ n) = v := by rw [hv, ← map_pow, hx]
  have hsplit : v ^ (p ^ n) = v ^ (p ^ n - 1) * v := by
    rw [← pow_succ]; congr 1; omega
  rcases lt_trichotomy v 1 with h | h | h
  · exfalso
    have h1 : v ^ (p ^ n - 1) < 1 := pow_lt_one₀ zero_le h (by omega)
    have : v ^ (p ^ n - 1) * v < v := mul_lt_of_lt_one_left (zero_lt_iff.2 hv0) h1
    rw [← hsplit, hvv] at this
    exact lt_irrefl _ this
  · exact h
  · exfalso
    have h1 : 1 < v ^ (p ^ n - 1) := one_lt_pow₀ h (by omega)
    have : v < v ^ (p ^ n - 1) * v := lt_mul_of_one_lt_left (zero_lt_iff.2 hv0) h1
    rw [← hsplit, hvv] at this
    exact lt_irrefl _ this

theorem kSet_sub {p : ℕ} [Fact p.Prime] [CharP (Cl K) p] {a b : Cl K}
    (ha : a ∈ kSet (K := K) p) (hb : b ∈ kSet (K := K) p) : a - b ∈ kSet (K := K) p := by
  obtain ⟨m, hm, h1⟩ := ha
  obtain ⟨k, hk, h2⟩ := hb
  have it : ∀ (y : Cl K) (a b : ℕ), y ^ (p ^ a) = y → y ^ (p ^ (a * b)) = y := by
    intro y a b h
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]
  refine ⟨m * k, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [sub_pow_char_pow, it a m k h1, mul_comm, it b k m h2]

theorem fr_const {p : ℕ} [hp : Fact p.Prime] [CharP (Cl K) p] {g : GK K}
    {u : ValuationSubring (Cl K)} {D : ℕ} (hg : Fr p g u D) {x : Cl K}
    (hx : x ∈ kSet (K := K) p) : g x = x ^ (p ^ D) := by
  by_cases h0 : x = 0
  · subst h0; simp [zero_pow (pow_ne_zero D hp.out.ne_zero)]
  obtain ⟨n, hn, hxn⟩ := hx
  have hxu : x ∈ u := by
    rw [← ValuationSubring.valuation_le_one_iff]
    rw [val_const hp.out u hn hxn h0]
  have hlt := hg.2.2 x hxu
  have hgx : g x ∈ kSet (K := K) p := ⟨n, hn, by rw [← map_pow, hxn]⟩
  have hxq : x ^ (p ^ D) ∈ kSet (K := K) p := ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, hxn]⟩
  obtain ⟨n', hn', hy⟩ := kSet_sub hgx hxq
  by_contra hne
  have hy0 : g x - x ^ (p ^ D) ≠ 0 := sub_ne_zero.2 hne
  rw [val_const hp.out u hn' hy hy0] at hlt
  exact lt_irrefl _ hlt

end ConstantFieldValuation
end G
end PadicSections
