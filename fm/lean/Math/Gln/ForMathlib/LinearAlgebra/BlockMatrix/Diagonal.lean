import Gln.ForMathlib.Compatibility02.Lemmas

namespace Matrix

variable {ι κ R : Type*}

theorem trace_submatrix_equiv [Fintype ι] [Fintype κ] [AddCommMonoid R] (A : Matrix κ κ R)
    (e : ι ≃ κ) : (A.submatrix e e).trace = A.trace :=
  e.sum_comp fun i ↦ A i i

theorem posDef_reindex_iff {A : Matrix ι ι ℝ} (e : ι ≃ κ) : (reindex e e A).PosDef ↔ A.PosDef :=
  ⟨fun h ↦ by simpa using h.submatrix e.injective, fun h ↦ h.submatrix e.symm.injective⟩

variable [Fintype ι] [Fintype κ]

theorem trace_fromBlocks [AddCommMonoid R] (A : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R)
    (D : Matrix κ κ R) : (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace]

theorem posDef_fromBlocks_zero_iff [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    {A : Matrix ι ι R} {B : Matrix κ κ R} : (fromBlocks A 0 0 B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  refine ⟨fun h ↦ ⟨h.submatrix Sum.inl_injective, h.submatrix Sum.inr_injective⟩, ?_⟩
  rintro ⟨hA, hB⟩
  refine .of_dotProduct_mulVec_pos (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) ?_
  intro x hx
  obtain ⟨u, v, rfl⟩ : ∃ u v, x = Sum.elim u v := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
  suffices 0 < star u ⬝ᵥ A *ᵥ u + star v ⬝ᵥ B *ᵥ v by
    simpa [fromBlocks_mulVec, Function.star_sumElim] using this
  rcases eq_or_ne u 0 with rfl | hu
  · have hv : v ≠ 0 := fun hv ↦ hx (by simp [hv])
    simpa using hB.dotProduct_mulVec_pos hv
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hu)
      (hB.posSemidef.dotProduct_mulVec_nonneg v)

variable [DecidableEq ι]

theorem blockDiagonal_mulVec_apply [Semiring R] (A : ι → Matrix κ κ R) (x : κ × ι → R) (a : κ)
    (j : ι) : (blockDiagonal A *ᵥ x) (a, j) = (A j *ᵥ fun b ↦ x (b, j)) a := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

end Matrix
