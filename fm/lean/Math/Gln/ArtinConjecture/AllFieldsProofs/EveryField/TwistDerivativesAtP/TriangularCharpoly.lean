import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.BlockUpperReindexed
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open Matrix

variable {A : Type} [CommRing A] {n k : ℕ} {e : Fin (k + 1) → Fin (n + 1)} (he : ∀ a, (e a).1 = a.1)
include he

theorem c3_charpoly_tri {M : Matrix (Fin (n + 1)) (Fin (n + 1)) A} (hM : ∀ i l : Fin (n + 1), l.1 ≤ k → k < i.1 → M i l = 0) :
    ∃ P, M.charpoly = (M.submatrix e e).charpoly * P := by
  let σ := Equiv.sumCompl (fun i : Fin (n + 1) => i.1 ≤ k)
  let N := Matrix.reindex σ.symm σ.symm M
  have h21 : N.toBlocks₂₁ = 0 := by
    ext i l
    exact hM i.1 l.1 l.2 (not_le.1 i.2)
  have hN : N.charpoly = N.toBlocks₁₁.charpoly * N.toBlocks₂₂.charpoly := by
    rw [← Matrix.fromBlocks_toBlocks N, h21, Matrix.charpoly_fromBlocks_zero₂₁]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂]
  let ε : Fin (k + 1) ≃ {i : Fin (n + 1) // i.1 ≤ k} :=
    Equiv.ofBijective (fun a => ⟨e a, by rw [he]; omega⟩)
      ⟨fun a b h => c3_e_inj he (congrArg Subtype.val h), fun m => let ⟨a, ha⟩ := c3_e_surj he m.1 m.2; ⟨a, Subtype.ext ha⟩⟩
  have h11 : (Matrix.reindex ε.symm ε.symm N.toBlocks₁₁) = M.submatrix e e := by
    ext a b
    rfl
  refine ⟨N.toBlocks₂₂.charpoly, ?_⟩
  rw [← Matrix.charpoly_reindex σ.symm M, hN, ← h11, Matrix.charpoly_reindex]
end ArtinAllFieldsProofs.KuranishiAtP
