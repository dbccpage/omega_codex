import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace NormalisedValuationTameInertia

variable {A : Type} [Field A] (W : ValuationSubring A) (t0 : A)

def Rep (f : A) (q : ℚ) : Prop :=
  ∃ (m : ℤ) (b : ℕ), 0 < b ∧ q = (m : ℚ) / b ∧ W.valuation f ^ b = W.valuation t0 ^ m

open Classical in
def normalisedRatValuation (f : A) : ℚ := if h : ∃ q, Rep W t0 f q then Classical.choose h else 0

variable {W t0}

theorem rep_uniq (ht0 : W.valuation t0 < 1) (ht00 : t0 ≠ 0) {f : A} {q q' : ℚ} (h : Rep W t0 f q)
    (h' : Rep W t0 f q') : q = q' := by
  obtain ⟨m, b, hb, rfl, e⟩ := h
  obtain ⟨m', b', hb', rfl, e'⟩ := h'
  have ht : 0 < W.valuation t0 := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht00)
  have h1 : W.valuation t0 ^ (m * b') = W.valuation t0 ^ (m' * b) := by
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ← e, ← e', ← pow_mul, ← pow_mul, mul_comm]
  have h2 := zpow_right_injective₀ ht ht0.ne h1
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hb0' : (b' : ℚ) ≠ 0 := by exact_mod_cast hb'.ne'
  rw [div_eq_div_iff hb0 hb0']
  exact_mod_cast h2

theorem rep_vq {f : A} (h : ∃ q, Rep W t0 f q) : Rep W t0 f (normalisedRatValuation W t0 f) := by
  rw [normalisedRatValuation, dif_pos h]; exact Classical.choose_spec h

theorem normalisedRatValuation_eq (ht0 : W.valuation t0 < 1) (ht00 : t0 ≠ 0) {f : A} {m : ℤ} {b : ℕ} (hb : 0 < b)
    (e : W.valuation f ^ b = W.valuation t0 ^ m) : normalisedRatValuation W t0 f = (m : ℚ) / b :=
  rep_uniq ht0 ht00 (rep_vq ⟨_, m, b, hb, rfl, e⟩) ⟨m, b, hb, rfl, e⟩

theorem normalisedRatValuation_mul (ht0 : W.valuation t0 < 1) (ht00 : t0 ≠ 0) {a c : A} (ha : ∃ q, Rep W t0 a q)
    (hc : ∃ q, Rep W t0 c q) : normalisedRatValuation W t0 (a * c) = normalisedRatValuation W t0 a + normalisedRatValuation W t0 c := by
  obtain ⟨m, b, hb, e1, e⟩ := rep_vq ha
  obtain ⟨m', b', hb', e1', e'⟩ := rep_vq hc
  rw [e1, e1']
  have hbb : 0 < b * b' := Nat.mul_pos hb hb'
  rw [normalisedRatValuation_eq ht0 ht00 (m := m * b' + m' * b) hbb (by
    rw [map_mul, mul_pow, zpow_add₀ ((Valuation.ne_zero_iff _).2 ht00), zpow_mul, zpow_mul,
      zpow_natCast, zpow_natCast, ← e, ← e', ← pow_mul, ← pow_mul, mul_comm b' b])]
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hb0' : (b' : ℚ) ≠ 0 := by exact_mod_cast hb'.ne'
  push_cast
  field_simp

theorem vq_le_vq_of_valuation_le (ht0 : W.valuation t0 < 1) (ht00 : t0 ≠ 0) {f g : A} (hf : ∃ q, Rep W t0 f q)
    (hg : ∃ q, Rep W t0 g q) (hle : W.valuation f ≤ W.valuation g) : normalisedRatValuation W t0 g ≤ normalisedRatValuation W t0 f := by
  obtain ⟨m, b, hb, e1, e⟩ := rep_vq hf
  obtain ⟨m', b', hb', e1', e'⟩ := rep_vq hg
  rw [e1, e1']
  have ht : 0 < W.valuation t0 := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht00)
  have h1 : W.valuation f ^ (b * b') ≤ W.valuation g ^ (b * b') := pow_le_pow_left₀ zero_le' hle _
  rw [pow_mul, e, mul_comm b b', pow_mul, e', ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul, zpow_le_zpow_iff_right_of_lt_one₀ ht ht0] at h1
  have hb0 : (0 : ℚ) < b := by exact_mod_cast hb
  have hb0' : (0 : ℚ) < b' := by exact_mod_cast hb'
  rw [div_le_div_iff₀ hb0' hb0]
  exact_mod_cast h1

theorem normalisedRatValuation_pos (ht0 : W.valuation t0 < 1) (ht00 : t0 ≠ 0) {f : A} (hf : ∃ q, Rep W t0 f q)
    (h1 : W.valuation f < 1) : 0 < normalisedRatValuation W t0 f := by
  obtain ⟨m, b, hb, e1, e⟩ := rep_vq hf
  rw [e1]
  have ht : 0 < W.valuation t0 := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht00)
  have h2 : W.valuation t0 ^ m < W.valuation t0 ^ (0 : ℤ) := by
    rw [← e, zpow_zero]; exact pow_lt_one₀ zero_le' h1 hb.ne'
  rw [zpow_lt_zpow_iff_right_of_lt_one₀ ht ht0] at h2
  have hb0 : (0 : ℚ) < b := by exact_mod_cast hb
  exact div_pos (by exact_mod_cast h2) hb0

theorem vq_nonneg_of_valuation_le_one (ht0 : W.valuation t0 < 1) (ht00 : t0 ≠ 0) {f : A} (hf : ∃ q, Rep W t0 f q)
    (h1 : W.valuation f ≤ 1) : 0 ≤ normalisedRatValuation W t0 f := by
  obtain ⟨m, b, hb, e1, e⟩ := rep_vq hf
  rw [e1]
  have ht : 0 < W.valuation t0 := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht00)
  have h2 : W.valuation t0 ^ m ≤ W.valuation t0 ^ (0 : ℤ) := by
    rw [← e, zpow_zero]; exact pow_le_one₀ zero_le' h1
  rw [zpow_le_zpow_iff_right_of_lt_one₀ ht ht0] at h2
  have hb0 : (0 : ℚ) < b := by exact_mod_cast hb
  exact div_nonneg (by exact_mod_cast h2) hb0.le

end NormalisedValuationTameInertia
end G
end PadicSections
