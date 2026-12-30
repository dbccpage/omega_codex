import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

theorem det_eq_det_submatrix_of_adjacent_rows {R : Type} [CommRing R] {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
    (k : Fin (m + 1))
    (h1 : ∀ j, M k.castSucc j = if j = (Fin.last m).castSucc then 1 else 0)
    (h2 : ∀ j, M k.succ j = if j = Fin.last (m + 1) then 1 else 0) :
    M.det = (M.submatrix (fun i => (k.castSucc).succAbove (k.succAbove i))
      (fun j => (Fin.castSucc (Fin.castSucc j)))).det := by
  have hsa : (k.castSucc).succAbove k = k.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
  have hsl : ((Fin.last m).castSucc).succAbove (Fin.last m) = Fin.last (m + 1) := by
    rw [Fin.succAbove_of_le_castSucc _ _ le_rfl, Fin.succ_last]
  rw [Matrix.det_succ_row M k.castSucc, Finset.sum_eq_single (Fin.last m).castSucc]
  · rw [h1, if_pos rfl, mul_one]
    rw [Matrix.det_succ_row _ k, Finset.sum_eq_single (Fin.last m)]
    · simp only [Matrix.submatrix_apply, hsa, hsl, h2, ↓reduceIte, Matrix.submatrix_submatrix]
      have hcol : (((Fin.last m).castSucc).succAbove ∘ (Fin.last m).succAbove) =
          fun j : Fin m => Fin.castSucc (Fin.castSucc j) := by
        funext j
        simp only [Function.comp_apply, Fin.succAbove_last]
        exact Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last j))
      rw [hcol]
      have hs : ((-1 : R) ^ ((k.castSucc : ℕ) + ((Fin.last m).castSucc : ℕ))) *
          ((-1 : R) ^ ((k : ℕ) + (Fin.last m : ℕ))) = 1 := by
        rw [← pow_add]
        apply Even.neg_one_pow
        simp only [Fin.val_castSucc]
        exact ⟨_, rfl⟩
      rw [mul_one, ← mul_assoc, hs, one_mul]
      rfl
    · intro j _ hj
      have : ((Fin.last m).castSucc).succAbove j ≠ Fin.last (m + 1) := by
        rw [← hsl]
        exact fun h => hj (Fin.succAbove_right_injective h)
      simp only [Matrix.submatrix_apply, hsa, h2, if_neg this, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    rw [h1, if_neg hj, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mem_range_succAbove_succAbove_iff {m : ℕ} (k : Fin (m + 1)) (x : Fin (m + 2)) :
    x ∈ Set.range (fun i : Fin m => (k.castSucc).succAbove (k.succAbove i)) ↔
      x ≠ k.castSucc ∧ x ≠ k.succ := by
  have hsa : (k.castSucc).succAbove k = k.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨Fin.succAbove_ne _ _, ?_⟩
    rw [← hsa]
    intro h
    exact Fin.succAbove_ne k i (Fin.succAbove_right_injective h)
  · rintro ⟨h1, h2⟩
    obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq h1
    have hy : y ≠ k := by rintro rfl; exact h2 hsa
    obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hy
    exact ⟨z, rfl⟩

end Cv

end PadicSections.G.ThetaVarieties
