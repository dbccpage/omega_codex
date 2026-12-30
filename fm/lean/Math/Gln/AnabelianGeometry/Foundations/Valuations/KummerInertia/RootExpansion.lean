import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {L A : Type} [Field L] [Field A] [Algebra L A]

def isParameterForValuationSubring (O : ValuationSubring A) (t0 : L) : Prop :=
  O.valuation (algebraMap L A t0) ≠ 0 ∧ O.valuation (algebraMap L A t0) < 1 ∧
    ∀ b : L, O.valuation (algebraMap L A b) < 1 →
      O.valuation (algebraMap L A b) ≤ O.valuation (algebraMap L A t0)

theorem valuation_pow_ne_parameter {O : ValuationSubring A} {t0 : L} (h : isParameterForValuationSubring O t0)
    {l : ℕ} (hl : 2 ≤ l) (g : L) :
    O.valuation (algebraMap L A g) ^ l ≠ O.valuation (algebraMap L A t0) := by
  intro he
  obtain ⟨h0, h1, h2⟩ := h
  set s := O.valuation (algebraMap L A t0) with hs
  set w := O.valuation (algebraMap L A g) with hw
  have hw1 : w < 1 := by
    by_contra hc0
    have hc : 1 ≤ w := not_lt.mp hc0
    have : 1 ≤ w ^ l := one_le_pow₀ hc
    rw [he] at this
    exact absurd h1 (not_lt.mpr this)
  have hws : w ≤ s := h2 g hw1
  have hs1 : s ≤ 1 := h1.le
  have e1 : s ≤ s ^ l := he.symm.le.trans (pow_le_pow_left₀ zero_le hws l)
  have e2 : s ^ l ≤ s ^ 2 := pow_le_pow_of_le_one zero_le hs1 hl
  have e3 : s ^ 2 < s := by
    rw [pow_two]
    have hpos : 0 < s := zero_lt_iff.mpr h0
    calc s * s < s * 1 := by
          exact mul_lt_mul_of_pos_left h1 hpos
      _ = s := mul_one s
  exact absurd (e1.trans e2) (not_le.mpr e3)

end G
end PadicSections

end

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem valuation_root_pow_ne {O : ValuationSubring A} {t0 : L} (h : isParameterForValuationSubring O t0)
    {l c : ℕ} (hl : l.Prime) {y : A} (hy : y ^ (l ^ c) = algebraMap L A t0) {d : ℕ}
    (hd0 : 0 < d) (hdn : d < l ^ c) (b : L) :
    O.valuation y ^ d ≠ O.valuation (algebraMap L A b) := by
  intro he
  set w := O.valuation y with hwdef
  have hwn : w ^ (l ^ c) = O.valuation (algebraMap L A t0) := by
    rw [hwdef, ← map_pow, hy]
  have hw0 : w ≠ 0 := by
    intro h0
    apply h.1
    rw [← hwn, h0, zero_pow (pow_ne_zero _ hl.ne_zero)]
  obtain ⟨e, hec, hge⟩ := (Nat.dvd_prime_pow hl).1 (Nat.gcd_dvd_right d (l ^ c))
  have hgd : Nat.gcd d (l ^ c) ≤ d := Nat.le_of_dvd hd0 (Nat.gcd_dvd_left _ _)
  have hel : e < c := by
    have : l ^ e < l ^ c := by rw [← hge]; exact lt_of_le_of_lt hgd hdn
    exact (Nat.pow_lt_pow_iff_right hl.one_lt).1 this
  have hbz := Nat.gcd_eq_gcd_ab d (l ^ c)
  set A1 := Nat.gcdA d (l ^ c)
  set B1 := Nat.gcdB d (l ^ c)
  have key : w ^ (l ^ e) = O.valuation (algebraMap L A (b ^ A1 * t0 ^ B1)) := by
    have h1 : w ^ ((l ^ e : ℕ) : ℤ) = w ^ ((d : ℤ) * A1 + ((l ^ c : ℕ) : ℤ) * B1) := by
      rw [← hbz, hge]
    rw [zpow_natCast] at h1
    rw [h1, zpow_add₀ hw0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, he, hwn,
      map_mul, map_mul, map_zpow₀, map_zpow₀, map_zpow₀, map_zpow₀]
  have hfin : O.valuation (algebraMap L A ((b ^ A1 * t0 ^ B1) ^ (l ^ (c - 1 - e)))) ^ l =
      O.valuation (algebraMap L A t0) := by
    rw [map_pow, map_pow, ← key, ← pow_mul, ← pow_mul, ← hwn]
    congr 1
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  exact valuation_pow_ne_parameter h hl.two_le _ hfin

end G
end PadicSections

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

theorem root_localParameter_ne_zero {O : ValuationSubring A} {t0 : L} (h : isParameterForValuationSubring O t0)
    {n : ℕ} {y : A} (hy : y ^ n = algebraMap L A t0) : y ≠ 0 := by
  intro h0
  apply h.1
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [pow_zero] at hy
    exfalso
    have := h.2.1
    rw [← hy, map_one] at this
    exact lt_irrefl _ this
  · rw [← hy, h0, zero_pow hn.ne', map_zero]

private theorem root_expansion_valuations_ne {O : ValuationSubring A} {t0 : L} (h : isParameterForValuationSubring O t0)
    {l c : ℕ} (hl : l.Prime) {y : A} (hy : y ^ (l ^ c) = algebraMap L A t0) (a : ℕ → L)
    {i j : ℕ} (hij : i < j) (hj : j < l ^ c)
    (heq : O.valuation (algebraMap L A (a i) * y ^ i) = O.valuation (algebraMap L A (a j) * y ^ j))
    (hne : O.valuation (algebraMap L A (a j) * y ^ j) ≠ 0) : False := by
  have hy0 : y ≠ 0 := root_localParameter_ne_zero h hy
  have hw0 : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have haj : O.valuation (algebraMap L A (a j)) ≠ 0 := by
    intro h0; apply hne; rw [map_mul, h0, zero_mul]
  have haj' : a j ≠ 0 := by
    intro h0; apply haj; rw [h0, map_zero, map_zero]
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  rw [map_mul, map_mul, map_pow, map_pow, pow_add, ← mul_assoc] at heq
  have hwi : O.valuation y ^ i ≠ 0 := pow_ne_zero _ hw0
  have h2 : O.valuation (algebraMap L A (a i)) =
      O.valuation (algebraMap L A (a (i + d))) * O.valuation y ^ d := by
    exact mul_right_cancel₀ hwi (heq.trans (mul_right_comm _ _ _))
  have h3 : O.valuation y ^ d = O.valuation (algebraMap L A (a i / a (i + d))) := by
    rw [map_div₀, map_div₀, h2, mul_div_cancel_left₀ _ haj]
  exact valuation_root_pow_ne h hl hy (by omega) (by omega) _ h3

theorem exists_dominant_term_root_expansion {O : ValuationSubring A} {t0 : L} (h : isParameterForValuationSubring O t0)
    {l c : ℕ} (hl : l.Prime) {y : A} (hy : y ^ (l ^ c) = algebraMap L A t0) (a : ℕ → L) :
    ∃ j < l ^ c, O.valuation (∑ i ∈ Finset.range (l ^ c), algebraMap L A (a i) * y ^ i) =
        O.valuation (algebraMap L A (a j) * y ^ j) ∧
      ∀ i < l ^ c, O.valuation (algebraMap L A (a i) * y ^ i) ≤
        O.valuation (algebraMap L A (a j) * y ^ j) := by
  classical
  have hn : 0 < l ^ c := pow_pos hl.pos c
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (l ^ c))
    (fun i => O.valuation (algebraMap L A (a i) * y ^ i)) ⟨0, Finset.mem_range.2 hn⟩
  refine ⟨j, Finset.mem_range.1 hj, ?_, fun i hi => hmax i (Finset.mem_range.2 hi)⟩
  by_cases hz : O.valuation (algebraMap L A (a j) * y ^ j) = 0
  · rw [hz]
    apply le_antisymm _ zero_le
    apply Valuation.map_sum_le
    intro i hi
    rw [← hz]; exact hmax i hi
  · apply Valuation.map_sum_eq_of_lt _ hj
    intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    refine lt_of_le_of_ne (hmax i hi.1) ?_
    intro heq
    have hi' := Finset.mem_range.1 hi.1
    have hj' := Finset.mem_range.1 hj
    rcases lt_or_gt_of_ne hi.2 with hlt | hlt
    · exact root_expansion_valuations_ne h hl hy a hlt hj' heq hz
    · exact root_expansion_valuations_ne h hl hy a hlt hi' heq.symm (heq ▸ hz)

end G
end PadicSections
