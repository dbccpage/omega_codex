import Mathlib

namespace PadicSections
namespace G
namespace GeomSumConstantValues

theorem geom_coprime (l q k : ℕ) (hl : l.Prime) (hq2 : 2 ≤ q) (hq : l ∣ q - 1)
    (hk : Nat.Coprime k l) : Nat.Coprime ((q ^ k - 1) / (q - 1)) l := by
  rw [← Nat.geomSum_eq hq2 k]
  have h1 : ((q : ZMod l)) = 1 := by
    have : ((q - 1 : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hq
    rw [Nat.cast_sub (by omega)] at this
    simpa [sub_eq_zero] using this
  have hs : ((∑ i ∈ Finset.range k, q ^ i : ℕ) : ZMod l) = (k : ZMod l) := by
    push_cast; simp [h1]
  apply Nat.Coprime.symm
  rw [Nat.Prime.coprime_iff_not_dvd hl]
  intro hd
  have h0 : ((∑ i ∈ Finset.range k, q ^ i : ℕ) : ZMod l) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hd
  rw [hs, ZMod.natCast_eq_zero_iff] at h0
  have := (Nat.Prime.coprime_iff_not_dvd hl).1 hk.symm
  exact this h0

theorem pow_iter {E : Type} [Monoid E] (p n : ℕ) (a : E) (ha : a ^ (p ^ n) = a) :
    ∀ k, a ^ (p ^ (n * k)) = a := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, ha]

theorem const_sub {E : Type} [CommRing E] (p : ℕ) [Fact p.Prime] [CharP E p] (a b : E)
    (ha : ∃ n : ℕ, 1 ≤ n ∧ a ^ (p ^ n) = a) (hb : ∃ n : ℕ, 1 ≤ n ∧ b ^ (p ^ n) = b) :
    ∃ n : ℕ, 1 ≤ n ∧ (a - b) ^ (p ^ n) = a - b := by
  obtain ⟨n, hn, ha⟩ := ha
  obtain ⟨m, hm, hb⟩ := hb
  refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
  rw [sub_pow_char_pow, pow_iter p n a ha m, mul_comm, pow_iter p m b hb n]

theorem val_const_one {E : Type} [Field E] (p : ℕ) [Fact p.Prime] (W : ValuationSubring E)
    (d : E) (hd : d ≠ 0) (n : ℕ) (hn : 1 ≤ n) (hdn : d ^ (p ^ n) = d) : W.valuation d = 1 := by
  have hp : 2 ≤ p ^ n := by
    have := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  have h1 : d ^ (p ^ n - 1) = 1 := by
    have : d ^ (p ^ n - 1) * d = 1 * d := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hdn, one_mul]
    exact mul_right_cancel₀ hd this
  have hv : (W.valuation d) ^ (p ^ n - 1) = 1 := by rw [← map_pow, h1, map_one]
  have hk : p ^ n - 1 ≠ 0 := by omega
  rcases lt_trichotomy (W.valuation d) 1 with h | h | h
  · exfalso
    have := pow_lt_one₀ (zero_le') h hk
    rw [hv] at this; exact lt_irrefl _ this
  · exact h
  · exfalso
    have := one_lt_pow₀ h hk
    rw [hv] at this; exact lt_irrefl _ this

theorem const_eq {E : Type} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] (W : ValuationSubring E)
    (a b : E) (ha : ∃ n : ℕ, 1 ≤ n ∧ a ^ (p ^ n) = a) (hb : ∃ n : ℕ, 1 ≤ n ∧ b ^ (p ^ n) = b)
    (h : W.valuation (a - b) < 1) : a = b := by
  by_contra hne
  obtain ⟨n, hn, hd⟩ := const_sub p a b ha hb
  have := val_const_one p W (a - b) (sub_ne_zero.2 hne) n hn hd
  rw [this] at h; exact lt_irrefl _ h

end GeomSumConstantValues
end G
end PadicSections
