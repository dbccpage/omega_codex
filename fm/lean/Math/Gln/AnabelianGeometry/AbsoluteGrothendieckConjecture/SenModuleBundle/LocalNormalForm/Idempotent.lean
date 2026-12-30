import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Statement

namespace AbsoluteGrothendieck.SenModuleBundle.Loc

open AbsoluteGrothendieck.SenModuleBundle.Stmt Matrix

theorem commute_of_senQuadraticRelation {A : Type} [CommRing A] [IsDomain A] {R : ℕ} {s : A}
    {T C : Matrix (Fin R) (Fin R) A} (hs : s ≠ 0) (h : senQuadraticRelation s T C) : T * C = C * T := by
  have h1 : s • (T * C) = s • (C * T) := by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← h]
    simp only [mul_sub, sub_mul, one_mul, mul_assoc]
  ext i j
  have := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hs this

theorem idempotentTraceIdentities_holds : idempotentTraceIdentities := by
  intro A _ _ R s T C hs h
  have hc := commute_of_senQuadraticRelation hs h
  refine ⟨hc, ?_, ?_⟩
  · have hsC : s • C = (1 - T) * T := h.symm
    simp only [senBlockIdempotent, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    congr 1
    rw [Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [smul_one_mul, hsC]; simp only [sub_mul, one_mul]; abel
    · rw [mul_smul_one, smul_one_mul, ← smul_add]; simp
    · rw [sub_mul, one_mul, ← hc]; abel
    · rw [mul_smul_one, hsC]; simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
  · simp only [senBlockIdempotent, Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag_apply]
    rw [Equiv.sum_comp finSumFinEquiv.symm (fun k => Matrix.fromBlocks T (s • 1) C (1 - T) k k),
      Fintype.sum_sum_type]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply,
      Finset.sum_sub_distrib, add_sub_cancel, Matrix.one_apply_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end AbsoluteGrothendieck.SenModuleBundle.Loc
