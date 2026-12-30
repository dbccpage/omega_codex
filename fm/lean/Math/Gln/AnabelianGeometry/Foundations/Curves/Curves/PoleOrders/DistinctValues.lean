import Mathlib

noncomputable section

namespace PadicSections
namespace V

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem zpow_lt_zpow_of_lt_one_of_lt {γ : Γ} (h0 : γ ≠ 0) (h1 : γ < 1) {a b : ℤ} (hab : a < b) :
    γ ^ b < γ ^ a := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + ((k + 1 : ℕ) : ℤ) := ⟨(b - a - 1).toNat, by omega⟩
  rw [zpow_add₀ h0, zpow_natCast]
  have hk : γ ^ (k + 1) < 1 := pow_lt_one₀ zero_le h1 (by omega)
  have hpos : 0 < γ ^ a := zpow_pos (zero_lt_iff.2 h0) a
  calc γ ^ a * γ ^ (k + 1) < γ ^ a * 1 := mul_lt_mul_of_pos_left hk hpos
    _ = γ ^ a := mul_one _

theorem zpow_le_zpow_iff_of_ne_zero_of_lt_one₂ {γ : Γ} (h0 : γ ≠ 0) (h1 : γ < 1) {a b : ℤ} :
    γ ^ b ≤ γ ^ a ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hc
    exact absurd h (not_le.2 (zpow_lt_zpow_of_lt_one_of_lt h0 h1 (not_le.1 hc)))
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact (zpow_lt_zpow_of_lt_one_of_lt h0 h1 h).le
    · exact le_rfl

theorem zpow_inj_of_ne_zero_of_lt_one₂ {γ : Γ} (h0 : γ ≠ 0) (h1 : γ < 1) {a b : ℤ} (h : γ ^ a = γ ^ b) :
    a = b :=
  le_antisymm ((zpow_le_zpow_iff_of_ne_zero_of_lt_one₂ h0 h1).1 h.ge) ((zpow_le_zpow_iff_of_ne_zero_of_lt_one₂ h0 h1).1 h.le)

theorem exists_valuation_sum_eq_max_of_injOn {R : Type*} [Ring R] (v : Valuation R Γ) {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (g : ι → R) (hinj : ∀ i ∈ s, ∀ j ∈ s, v (g i) = v (g j) → i = j) :
    ∃ j ∈ s, v (∑ i ∈ s, g i) = v (g j) ∧ ∀ i ∈ s, v (g i) ≤ v (g j) := by
  classical
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => v (g i)) hs
  refine ⟨j, hj, ?_, hmax⟩
  apply Valuation.map_sum_eq_of_lt v hj
  intro i hi
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  exact lt_of_le_of_ne (hmax i hi.1) (fun h => hi.2 (hinj i hi.1 j hj h))

theorem linearIndependent_of_valuation_injective {L R : Type*} [Field L] [Field R] [Algebra L R] (v : Valuation R Γ)
    (hc : ∀ c : L, c ≠ 0 → v (algebraMap L R c) = 1) {α : Type*} (e : α → R)
    (he : ∀ a, v (e a) ≠ 0) (hinj : ∀ a b, v (e a) = v (e b) → a = b) :
    LinearIndependent L e := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
  have hv : ∀ a ∈ l.support, v (l a • e a) = v (e a) := by
    intro a ha
    rw [Algebra.smul_def, map_mul, hc _ (Finsupp.mem_support_iff.1 ha), one_mul]
  obtain ⟨j, hj, hsum, -⟩ := exists_valuation_sum_eq_max_of_injOn v l.support hs (fun a => l a • e a)
    (fun a ha b hb h => hinj a b (by rw [← hv a ha, ← hv b hb]; exact h))
  rw [hl, map_zero, hv j hj] at hsum
  exact he j hsum.symm

end V
end PadicSections
