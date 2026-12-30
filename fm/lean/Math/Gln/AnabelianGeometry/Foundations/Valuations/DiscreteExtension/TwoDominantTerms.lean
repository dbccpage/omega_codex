import Mathlib

namespace PadicSections
namespace G

open Polynomial

theorem exists_two_terms_valuation_eq_of_eval_eq_zero {A Γ : Type} [Field A] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation A Γ) (f : A[X]) (hf : f ≠ 0) (x : A) (hx0 : x ≠ 0) (hx : f.eval x = 0) :
    ∃ i j : ℕ, i < j ∧ j ≤ f.natDegree ∧ f.coeff i ≠ 0 ∧ f.coeff j ≠ 0 ∧
      v (f.coeff i) * v x ^ i = v (f.coeff j) * v x ^ j := by
  set T : ℕ → Γ := fun i => v (f.coeff i * x ^ i) with hT
  have hne : (Finset.range (f.natDegree + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ T hne
  have hTd : T f.natDegree ≠ 0 := by
    simp only [hT, map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff v).2 (leadingCoeff_ne_zero.2 hf))
      (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hx0))
  have hM : T i0 ≠ 0 := by
    intro h0
    have := hmax f.natDegree (by simp)
    rw [h0] at this
    exact hTd (le_antisymm this zero_le)
  have hex : ∃ j ∈ Finset.range (f.natDegree + 1), j ≠ i0 ∧ T j = T i0 := by
    by_contra hcon
    push Not at hcon
    have hlt : ∀ j ∈ (Finset.range (f.natDegree + 1)).erase i0, v (f.coeff j * x ^ j) < T i0 := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_erase.1 hj
      exact lt_of_le_of_ne (hmax j hj2) (hcon j hj2 hj1)
    have hsum := Valuation.map_sum_lt v hM hlt
    have hsplit : f.eval x = f.coeff i0 * x ^ i0 +
        ∑ j ∈ (Finset.range (f.natDegree + 1)).erase i0, f.coeff j * x ^ j := by
      rw [eval_eq_sum_range, Finset.add_sum_erase _ (fun j => f.coeff j * x ^ j) hi0]
    have h2 := Valuation.map_add_eq_of_lt_left v hsum
    rw [← hsplit, hx, map_zero] at h2
    exact hM h2.symm
  obtain ⟨j, hj, hji, hTj⟩ := hex
  have hcj : f.coeff j ≠ 0 := by
    intro h; apply hM; rw [← hTj]; simp [hT, h]
  have hci : f.coeff i0 ≠ 0 := by
    intro h; apply hM; simp [hT, h]
  have hj' : j ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hi' : i0 ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi0)
  simp only [hT, map_mul, map_pow] at hTj
  rcases lt_or_gt_of_ne hji with h | h
  · exact ⟨j, i0, h, hi', hcj, hci, hTj⟩
  · exact ⟨i0, j, h, hj', hci, hcj, hTj.symm⟩

end G
end PadicSections
