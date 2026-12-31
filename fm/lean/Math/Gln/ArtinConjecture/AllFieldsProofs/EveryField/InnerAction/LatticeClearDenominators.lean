import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplexesToMatrices

theorem clear_finset {K0 : Type} [Field K0] (D : Subring K0)
    (frac : ∀ z : K0, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z * b = a) (s : Finset K0) :
    ∃ c : K0, c ∈ D ∧ c ≠ 0 ∧ ∀ z ∈ s, c * z ∈ D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, D.one_mem, one_ne_zero, by simp⟩
  | insert z s hz ih =>
    obtain ⟨c, hcD, hc0, hc⟩ := ih
    obtain ⟨a, haD, b, hbD, hb0, hzb⟩ := frac z
    refine ⟨c * b, D.mul_mem hcD hbD, mul_ne_zero hc0 hb0, ?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with h | hw
    · have : c * b * w = c * a := by rw [h, ← hzb]; ring
      rw [this]; exact D.mul_mem hcD haD
    · have : c * b * w = b * (c * w) := by ring
      rw [this]; exact D.mul_mem hbD (hc w hw)

theorem clear_fun {K0 ι : Type} [Field K0] [Fintype ι] (D : Subring K0)
    (frac : ∀ z : K0, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z * b = a) (z : ι → K0) :
    ∃ c : K0, c ∈ D ∧ c ≠ 0 ∧ ∀ i, c * z i ∈ D := by
  classical
  obtain ⟨c, h1, h2, h3⟩ := clear_finset D frac (Finset.univ.image z)
  exact ⟨c, h1, h2, fun i => h3 _ (Finset.mem_image_of_mem z (Finset.mem_univ i))⟩

end ArtinAllFieldsProofs.ComplexesToMatrices
