import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem pow_mem_iff_leastExponent_dvd {G : Type} [Group G] (H : Subgroup G) (si : G) (n : ℕ) (hn1 : 1 ≤ n)
    (hn : si ^ n ∈ H) (j : ℕ) :
    si ^ j ∈ H ↔ sInf {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H} ∣ j := by
  set e := sInf {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H} with he_def
  have hne : ∃ e : ℕ, 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H := ⟨n, hn1, by simpa using hn⟩
  have hmem : e ∈ {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H} := Nat.sInf_mem hne
  obtain ⟨he1, heH⟩ := hmem
  simp only [one_mul, inv_one, mul_one] at heH
  constructor
  · intro hj
    have hdec : j % e + e * (j / e) = j := Nat.mod_add_div j e
    have hr : si ^ (j % e) ∈ H := by
      have h3 : si ^ (j % e) = si ^ j * ((si ^ e) ^ (j / e))⁻¹ := by
        rw [← pow_mul, eq_mul_inv_iff_mul_eq, ← pow_add, hdec]
      rw [h3]
      exact H.mul_mem hj (H.inv_mem (H.pow_mem heH _))
    by_contra hnd
    have hpos : 0 < j % e := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have hle := Nat.sInf_le (s := {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H})
      (m := j % e) ⟨hpos, by simpa using hr⟩
    rw [← he_def] at hle
    exact absurd (Nat.mod_lt j (by omega)) (not_lt.2 hle)
  · rintro ⟨q, rfl⟩
    rw [pow_mul]
    exact H.pow_mem heH q

theorem one_le_leastExponent_mem_subgroup {G : Type} [Group G] (H : Subgroup G) (si : G) (n : ℕ) (hn1 : 1 ≤ n)
    (hn : si ^ n ∈ H) : 1 ≤ sInf {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H} :=
  (Nat.sInf_mem (s := {e : ℕ | 1 ≤ e ∧ 1 * si ^ e * 1⁻¹ ∈ H}) ⟨n, hn1, by simpa using hn⟩).1

theorem zpow_injective_of_lt_one_withZero {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} (h0 : x ≠ 0)
    (h1 : x < 1) {i j : ℤ} (h : x ^ i = x ^ j) : i = j :=
  zpow_right_injective₀ (zero_lt_iff.2 h0) h1.ne h

theorem eq_of_mutual_zpow_of_lt_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x y : Γ} (hx0 : x ≠ 0)
    (hx1 : x < 1) (hy1 : y < 1) {i j : ℤ} (hi : x = y ^ i) (hj : y = x ^ j) : x = y := by
  have e1 : x ^ (1 : ℤ) = x ^ (j * i) := by rw [zpow_one, zpow_mul, ← hj, ← hi]
  have hji := zpow_injective_of_lt_one_withZero hx0 hx1 e1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hji.symm with h | h
  · rw [hj, h, zpow_one]
  · exfalso
    rw [h, zpow_neg, zpow_one] at hj
    have : 1 < x⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 hx0)).2 hx1
    rw [← hj] at this
    exact absurd hy1 (not_lt.2 this.le)

end G
end PadicSections

end
