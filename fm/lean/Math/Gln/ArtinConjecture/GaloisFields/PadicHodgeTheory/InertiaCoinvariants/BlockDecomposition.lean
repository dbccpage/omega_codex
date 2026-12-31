import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.InertiaCoinvariants.SuccessiveExtension
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data Matrix Module IsLocalRing

noncomputable section
namespace ArtinGaloisProofs.ArtinianInertiaCoinvariants
variable {p : ℕ} [Fact p.Prime]

theorem blocks {F : LocalLiftingRing.Cf p} {A : Type} [CommRing A] [Algebra F A] (ψ : A →ₐ[F] F) {ε : A} {ℓ' m : ℕ}
    (b' : Basis (Fin ℓ') F (A ⧸ Ideal.span {ε})) (B : Basis (Fin (ℓ' + 1)) F A) (M : Matrix (Fin m) (Fin m) A)
    (h1 : ∀ i j, blk B M (i, Fin.last ℓ') (j, Fin.last ℓ') = ψ (M i j))
    (h2 : ∀ i j (a : Fin ℓ'), blk B M (i, a.castSucc) (j, Fin.last ℓ') = 0)
    (h3 : ∀ i j (a c : Fin ℓ'), blk B M (i, a.castSucc) (j, c.castSucc) =
        blk b' (M.map (Ideal.Quotient.mk (Ideal.span {ε}))) (i, a) (j, c)) :
    ∃ C, reindex (eB m ℓ') (eB m ℓ') (rl F B M) = reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (M.map fun x => ((ψ x : F) : PadicAlgClosure p)) C 0 (rl F b' (M.map (Ideal.Quotient.mk (Ideal.span {ε}))))) := by
  refine ⟨(reindex finSumFinEquiv.symm finSumFinEquiv.symm
    (reindex (eB m ℓ') (eB m ℓ') (rl F B M))).toBlocks₁₂, ?_⟩
  ext x y
  obtain ⟨x', rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨y', rfl⟩ := finSumFinEquiv.surjective y
  rcases x' with i | x'
  · rcases y' with j | y'
    · simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, map_apply]
      rw [eB_symm_inl_eq_last, eB_symm_inl_eq_last, restrictScalarsMatrix_apply₇]
      simp [blk] at h1
      rw [h1]
    · simp [reindex_apply, toBlocks₁₂]
  · obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective x'
    rcases y' with j | y'
    · simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [eB_symm_inr_eq_castSucc, eB_symm_inl_eq_last, restrictScalarsMatrix_apply₇]
      simp [blk] at h2
      rw [h2]; rfl
    · obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective y'
      simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₂₂]
      rw [eB_symm_inr_eq_castSucc, eB_symm_inr_eq_castSucc, restrictScalarsMatrix_apply₇, restrictScalarsMatrix_apply₇]
      have := h3 i j a c
      simp only [blk] at this
      rw [this]

end ArtinGaloisProofs.ArtinianInertiaCoinvariants
