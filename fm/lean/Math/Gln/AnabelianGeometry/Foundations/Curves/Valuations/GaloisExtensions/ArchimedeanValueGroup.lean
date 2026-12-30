import Mathlib

noncomputable section

namespace PadicSections
namespace K
namespace ArchimedeanValuationEventually

def Arch (Γ : Type) [LinearOrderedCommGroupWithZero Γ] : Prop :=
  ∀ a b : Γ, a < 1 → b ≠ 0 → ∃ n : ℕ, a ^ n < b

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

theorem evAll {ι : Type} (s : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ s, ∃ N, ∀ n ≥ N, P i n) : ∃ N, ∀ i ∈ s, ∀ n ≥ N, P i n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨N1, h1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨N2, h2⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨max N1 N2, fun i hi n hn => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h1 n (le_of_max_le_left hn)
    · exact h2 i hi n (le_of_max_le_right hn)

theorem evLt (hA : Arch Γ) {a b : Γ} (ha : a < 1) (hb : b ≠ 0) :
    ∃ N, ∀ n ≥ N, a ^ n < b := by
  obtain ⟨n0, h0⟩ := hA a b ha hb
  exact ⟨n0, fun n hn => lt_of_le_of_lt (pow_le_pow_right_of_le_one' ha.le hn) h0⟩

theorem evGt (hA : Arch Γ) {a : Γ} (b : Γ) (ha : 1 < a) :
    ∃ N, ∀ n ≥ N, b < a ^ n := by
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨0, fun n _ => pos_iff_ne_zero.2 (pow_ne_zero _ ha0)⟩
  have hai : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  obtain ⟨N, hN⟩ := evLt hA hai (inv_ne_zero hb)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [inv_pow] at h1
  exact (inv_lt_inv₀ (pos_iff_ne_zero.2 (pow_ne_zero _ ha0)) (pos_iff_ne_zero.2 hb)).1 h1

end ArchimedeanValuationEventually
end K
end PadicSections

end
