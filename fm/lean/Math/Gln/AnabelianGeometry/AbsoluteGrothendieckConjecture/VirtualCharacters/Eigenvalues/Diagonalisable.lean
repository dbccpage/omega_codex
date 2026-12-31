import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.CharacterDefs

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.FiniteOrderEigenvalues
open Polynomial Module Module.End

set_option autoImplicit false

theorem diag_main : FiniteOrderDiagonalizable := by
  intro d e M he hM
  classical
  set f : End ℂ (Fin d → ℂ) := Matrix.toLinAlgEquiv' M with hfdef
  have hfe : f ^ e = 1 := by rw [hfdef, ← map_pow, hM, map_one]
  have hss : f.IsSemisimple := by
    apply isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ e - C 1)
    · exact (separable_X_pow_sub_C (1:ℂ) (by exact_mod_cast he.ne') one_ne_zero).squarefree
    · simp [hfe]
  let eD := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.eigenspaces_iSupIndep hss.iSup_eigenspace_eq_top
  let I := (ν : ℂ) × Fin (finrank ℂ (f.eigenspace ν))
  let v : Basis I ℂ (Fin d → ℂ) := eD.collectedBasis fun μ ↦ finBasis ℂ (f.eigenspace μ)
  have hsv (i : I) : f (v i) = i.1 • v i :=
    mem_eigenspace_iff.mp (eD.collectedBasis_mem _ i)
  let σ : I ≃ Fin d := v.indexEquiv (Pi.basisFun ℂ (Fin d))
  let b := v.reindex σ
  let w : Fin d → ℂ := fun j => (σ.symm j).1
  have hb (j : Fin d) : M.mulVec (b j) = w j • b j := by
    have := hsv (σ.symm j)
    simpa [b, Basis.reindex_apply, hfdef, Matrix.toLinAlgEquiv'_apply] using this
  refine ⟨(Pi.basisFun ℂ (Fin d)).toMatrix b, b.toMatrix (Pi.basisFun ℂ (Fin d)), w,
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _, ?_, ?_⟩
  · intro j
    have hne : b j ≠ 0 := b.ne_zero j
    have hpow : ∀ n : ℕ, (M ^ n).mulVec (b j) = w j ^ n • b j := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
    have h1 := hpow e
    rw [hM, Matrix.one_mulVec] at h1
    by_contra hw
    apply hne
    have : (w j ^ e - 1) • b j = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hw)
  · have hMS : M * (Pi.basisFun ℂ (Fin d)).toMatrix b =
        (Pi.basisFun ℂ (Fin d)).toMatrix b * Matrix.diagonal w := by
      ext i j
      have := congrFun (hb j) i
      rw [Matrix.mul_diagonal, Matrix.mul_apply]
      simp only [Basis.toMatrix_apply, Pi.basisFun_repr]
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [this, mul_comm]
    calc M = M * ((Pi.basisFun ℂ (Fin d)).toMatrix b * b.toMatrix (Pi.basisFun ℂ (Fin d))) := by
          rw [Basis.toMatrix_mul_toMatrix_flip, mul_one]
      _ = _ := by rw [← mul_assoc, hMS, mul_assoc]

end AbsoluteGrothendieck.VirtualCharacterLemmas.FiniteOrderEigenvalues
