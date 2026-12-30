import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusBasis.ValuationOfSums

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusBasisNoCancellation

variable {K : Type} [Field K] (v : ValuationSubring K) {t : K}

theorem pi_pos (ht0 : t ≠ 0) : 0 < v.valuation t :=
  zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0)

theorem term_val (p : ℕ) (ht0 : t ≠ 0) (a : K) (k : ℤ) (hk : v.valuation a = v.valuation t ^ k) (i : ℕ) :
    v.valuation (a ^ p * t ^ i) = v.valuation t ^ ((p : ℤ) * k + i) := by
  have h0 : v.valuation t ≠ 0 := (pi_pos v ht0).ne'
  rw [map_mul, map_pow, map_pow, hk, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, zpow_add₀ h0, mul_comm k]

theorem ceil_le_of (p : ℕ) (hp : 0 < p) (m k : ℤ) (h : m ≤ (p : ℤ) * k) : ⌈((m : ℤ) : ℚ) / p⌉ ≤ k := by
  rw [Int.ceil_le, div_le_iff₀ (by exact_mod_cast hp)]
  have : ((m : ℤ) : ℚ) ≤ ((p : ℤ) * k : ℤ) := by exact_mod_cast h
  push_cast at this; linarith

theorem le_mul_ceil (p : ℕ) (hp : 0 < p) (m : ℤ) : m ≤ (p : ℤ) * ⌈((m : ℤ) : ℚ) / p⌉ := by
  have h1 := Int.le_ceil (((m : ℤ) : ℚ) / p)
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have h2 : ((m : ℤ) : ℚ) ≤ (p : ℚ) * (⌈((m : ℤ) : ℚ) / p⌉ : ℚ) := by
    rw [div_le_iff₀ hp'] at h1; linarith
  exact_mod_cast h2

variable {p : ℕ} [NeZero p]

theorem distinct (ht : InverseFrobeniusLinearOrders.OrdOne v t) (ht0 : t ≠ 0)
    (hdisc : ∀ x : K, x ≠ 0 → ∃ j : ℤ, v.valuation x = v.valuation t ^ j) (a : Fin p → K) :
    ∀ i ∈ (Finset.univ : Finset (Fin p)), ∀ j ∈ (Finset.univ : Finset (Fin p)), i ≠ j →
      a i ^ p * t ^ (i : ℕ) ≠ 0 → a j ^ p * t ^ (j : ℕ) ≠ 0 →
      v.valuation (a i ^ p * t ^ (i : ℕ)) ≠ v.valuation (a j ^ p * t ^ (j : ℕ)) := by
  intro i _ j _ hij hi hj heq
  have hai : a i ≠ 0 := fun h => hi (by rw [h, zero_pow (NeZero.ne p), zero_mul])
  have haj : a j ≠ 0 := fun h => hj (by rw [h, zero_pow (NeZero.ne p), zero_mul])
  obtain ⟨k, hk⟩ := hdisc _ hai
  obtain ⟨k', hk'⟩ := hdisc _ haj
  rw [term_val v p ht0 _ k hk, term_val v p ht0 _ k' hk'] at heq
  have hinj := zpow_right_injective₀ (pi_pos v ht0) ht.1.ne heq
  have hi' := i.isLt
  have hj' := j.isLt
  apply hij
  apply Fin.ext
  have e : (p : ℤ) * (k' - k) = (i : ℕ) - (j : ℕ) := by linarith
  rcases lt_trichotomy (k' - k) 0 with hl | hz | hg
  · exfalso
    have : (p : ℤ) * (k' - k) ≤ -(p : ℤ) := by nlinarith
    have : ((i : ℕ) : ℤ) < p := by exact_mod_cast hi'
    have : ((j : ℕ) : ℤ) < p := by exact_mod_cast hj'
    omega
  · rw [hz, mul_zero] at e; omega
  · exfalso
    have : (p : ℤ) ≤ (p : ℤ) * (k' - k) := by nlinarith
    have : ((i : ℕ) : ℤ) < p := by exact_mod_cast hi'
    have : ((j : ℕ) : ℤ) < p := by exact_mod_cast hj'
    omega

theorem inj (ht : InverseFrobeniusLinearOrders.OrdOne v t) (ht0 : t ≠ 0)
    (hdisc : ∀ x : K, x ≠ 0 → ∃ j : ℤ, v.valuation x = v.valuation t ^ j) (a : Fin p → K)
    (h : ∑ i, a i ^ p * t ^ (i : ℕ) = 0) : a = 0 := by
  funext i
  have := FrobeniusBasisValuation.sum_ge v (fun i => a i ^ p * t ^ (i : ℕ)) Finset.univ (distinct v ht ht0 hdisc a) i
    (Finset.mem_univ i)
  rw [h, map_zero] at this
  have h2 : a i ^ p * t ^ (i : ℕ) = 0 := (Valuation.zero_iff _).1 (le_antisymm this (zero_le'))
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact pow_eq_zero_iff (NeZero.ne p) |>.1 h3
  · exact absurd (pow_eq_zero_iff' |>.1 h3).1 ht0

theorem coeff0 (ht : InverseFrobeniusLinearOrders.OrdOne v t) (ht0 : t ≠ 0)
    (hdisc : ∀ x : K, x ≠ 0 → ∃ j : ℤ, v.valuation x = v.valuation t ^ j) (a : Fin p → K) (m : ℤ)
    (h : v.valuation (∑ i, a i ^ p * t ^ (i : ℕ)) ≤ v.valuation t ^ m) :
    v.valuation (a 0) ≤ v.valuation t ^ ⌈((m : ℤ) : ℚ) / p⌉ := by
  have h1 := FrobeniusBasisValuation.sum_ge v (fun i => a i ^ p * t ^ (i : ℕ)) Finset.univ (distinct v ht ht0 hdisc a) 0
    (Finset.mem_univ 0)
  by_cases ha : a 0 = 0
  · rw [ha, map_zero]; exact zero_le'
  obtain ⟨k, hk⟩ := hdisc _ ha
  have h2 := h1.trans h
  rw [term_val v p ht0 _ k hk] at h2
  rw [zpow_le_zpow_iff_right_of_lt_one₀ (pi_pos v ht0) ht.1] at h2
  rw [hk, zpow_le_zpow_iff_right_of_lt_one₀ (pi_pos v ht0) ht.1]
  apply ceil_le_of p (Nat.pos_of_ne_zero (NeZero.ne p))
  simp at h2; linarith

end FrobeniusBasisNoCancellation
end G
end PadicSections
