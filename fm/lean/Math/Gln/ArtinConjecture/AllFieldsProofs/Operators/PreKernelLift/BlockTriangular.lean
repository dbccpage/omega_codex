import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cube
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix
namespace ArtinAllFieldsProofs.BoxDecompositionLift
open ArtinAllFields.EF.Op

def side (a b : ℕ) (i : Fin (a + b)) : Bool := (finSumFinEquiv.symm i).isRight

variable {a b : ℕ} {R : Type} [CommRing R]

theorem side_inl (i : Fin a) : side a b (finSumFinEquiv (Sum.inl i)) = false := by simp [side]
theorem side_inr (i : Fin b) : side a b (finSumFinEquiv (Sum.inr i)) = true := by simp [side]

theorem tri_apply (l : SquareMatrix₁₃ a R × SquareMatrix₁₃ b R) (w : Matrix (Fin a) (Fin b) R) (i j : Fin (a + b)) :
    tri l w i j = fromBlocks l.1 w 0 l.2 (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := rfl

theorem blockTriangular_tri (l : SquareMatrix₁₃ a R × SquareMatrix₁₃ b R) (w : Matrix (Fin a) (Fin b) R) : BlockTriangular (tri l w) (side a b) := by
  intro i j h
  rw [tri_apply]
  revert h
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  rcases i' with i' | i' <;> rcases j' with j' | j' <;> simp [side]

theorem exists_tri_of_blockTriangular {M : SquareMatrix₁₃ (a + b) R} (h : BlockTriangular M (side a b)) :
    ∃ l w, M = tri l w := by
  refine ⟨((blk.symm M).toBlocks₁₁, (blk.symm M).toBlocks₂₂), (blk.symm M).toBlocks₁₂, ?_⟩
  ext i j
  rw [tri_apply]
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  rcases i' with i' | i' <;> rcases j' with j' | j' <;> simp [blk, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂]
  exact h (by simp [side])

theorem tri_zero_single (c : Fin a) (r : Fin b) (t : R) :
    tri 0 (Matrix.single c r t) = Matrix.single (finSumFinEquiv (Sum.inl c)) (finSumFinEquiv (Sum.inr r)) t := by
  ext i j
  rw [tri_apply]
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  rcases i' with i' | i' <;> rcases j' with j' | j' <;> simp [Matrix.single_apply] <;>
    (intro h1 h2; exfalso; simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h1 h2
     first | (have := i'.isLt; have := j'.isLt; have := c.isLt; have := r.isLt; omega))

end ArtinAllFieldsProofs.BoxDecompositionLift
