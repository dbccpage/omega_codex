import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.RealPartVanishing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_fold (pR pI embedding_pR_eq_add_sigma_div_two embedding_pI_eq_sub_sigma_div realPart_add_delta_mul_imagPart pR_embedding_add_delta_mul pI_add_delta_mul)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

section
variable {n r j L : ℕ}
variable (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K)
  (cc : Fin L → Q.y.K)

theorem NE_apply (hl : j + r = n + L) (h2r : 2 * r < n) (i c : Fin n) :
    (IwasawaCorrectionMatrix Q X cc yk * LowerBlock Q n r (Q.eJ n r j)) i c =
      if h : r ≤ i.val ∧ i.val < j - 1 ∧ L + 1 ≤ c.val ∧ c.val < r then
        Q.e.f (-(cX Q X cc ⟨i.val - r, by omega⟩) * wv Q yk ⟨n - r + c.val, by omega⟩) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨n - r + c.val, by omega⟩ : Fin n)]
    · simp only [IwasawaCorrectionMatrix, LowerBlock, QL.eJ, of_apply]
      rw [dif_pos ⟨h.1, h.2.1, by omega⟩, dif_pos ⟨by omega, h.2.2.2⟩, if_pos ⟨by omega, by omega⟩]
      simp
    · intro t _ ht
      have : t.val ≠ n - r + c.val := fun e => ht (Fin.ext e)
      simp only [IwasawaCorrectionMatrix, LowerBlock, QL.eJ, of_apply]
      split_ifs <;> first | (exfalso; omega) | simp
    · simp
  · refine Finset.sum_eq_zero fun t _ => ?_
    simp only [IwasawaCorrectionMatrix, LowerBlock, QL.eJ, of_apply]
    split_ifs <;> first | (exfalso; omega) | simp

end
end ArtinGaloisProofs.LeftColumnCoordinates
