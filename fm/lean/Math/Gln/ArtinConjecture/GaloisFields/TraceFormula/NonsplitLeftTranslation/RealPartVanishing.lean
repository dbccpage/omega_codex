import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.LowerBlockEntries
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

theorem pR_Yh_eq_zero_middle_rows (hLr : L < r) (hjn : j < n) (hrj : r + 1 < j) (hL : n < j + r) (h2r : 2 * r < n) (a b : Fin n)
    (h1 : r ≤ a.val) (h2 : a.val < j - 1) (hab : a.val < b.val) : pR Q (CorrectedSectionMatrix Q X yd yk cc a b) = 0 := by
  set c := cX Q X cc ⟨a.val - r, by omega⟩
  rw [correctedSectionMatrix_apply Q X yd yk cc hLr hjn a b h1 h2, realPart_sub, realPart_sub, Yf_apply_middle_rows Q X yd yk hrj a b h1 h2 hab, pR_delta_mul_embedding_eq_zero,
    Yf_apply_eq_Yk_of_le_row Q X yd yk hrj hL h2r ⟨j, hjn⟩ b (by simp), pR_finset_sum]
  have hmid : pR Q (Q.δv * Q.e.f c * SectionLowerRowEntry Q yk ⟨j, hjn⟩ b) = c * pR Q (Q.δv * SectionLowerRowEntry Q yk ⟨j, hjn⟩ b) := by
    rw [show Q.δv * Q.e.f c * SectionLowerRowEntry Q yk ⟨j, hjn⟩ b = Q.e.f c * (Q.δv * SectionLowerRowEntry Q yk ⟨j, hjn⟩ b) by ring, pR_embedding_mul]
  rw [hmid]
  by_cases hb : j + 1 ≤ b.val
  · have hterm : ∀ t : Fin n, pR Q (IwasawaCorrectionMatrix Q X cc yk a t * SectionSubLowerPart Q X yd yk t b) = -c * (wv Q yk t * LowerBlockRealPart Q yk t b) := by
      intro t
      by_cases ht : j + 1 ≤ t.val
      · simp only [IwasawaCorrectionMatrix, of_apply]
        rw [dif_pos ⟨h1, h2, ht⟩, pR_embedding_mul, Yf_apply_eq_Yk_of_le_row Q X yd yk hrj hL h2r t b (by omega)]
        simp only [LowerBlockRealPart, of_apply, if_pos (And.intro ht hb)]
        ring
      · simp only [IwasawaCorrectionMatrix, of_apply]
        rw [dif_neg (by omega), zero_mul, realPart_zero]
        simp only [LowerBlockRealPart, of_apply, if_neg (show ¬ (j + 1 ≤ t.val ∧ j + 1 ≤ b.val) by omega)]
        rw [if_neg (fun e => by subst e; omega)]
        ring
    rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum]
    have hv : ∑ t, wv Q yk t * LowerBlockRealPart Q yk t b = deltaRowRealPart Q yk b := by
      rw [← vecMul_wv_Rm_eq_bet Q yk]; rfl
    rw [hv]
    simp only [deltaRowRealPart, dif_pos (And.intro hjn hb)]
    ring
  · have hz : ∀ t : Fin n, pR Q (IwasawaCorrectionMatrix Q X cc yk a t * SectionSubLowerPart Q X yd yk t b) = 0 := by
      intro t
      by_cases ht : j + 1 ≤ t.val
      · rw [Yf_eq_zero_below_diagonal Q X yd yk t b (by omega), mul_zero, realPart_zero]
      · simp only [IwasawaCorrectionMatrix, of_apply]
        rw [dif_neg (by omega), zero_mul, realPart_zero]
    rw [Finset.sum_congr rfl fun t _ => hz t, Finset.sum_const_zero]
    by_cases hbj : b.val = j
    · have : b = ⟨j, hjn⟩ := Fin.ext hbj
      subst this
      rw [Yk_diag_eq_one, show Q.δv * (1 : Q.x.K) = Q.δv * Q.e.f 1 by simp, pR_delta_mul_embedding_eq_zero]
      ring
    · rw [Yk_eq_zero_below_diagonal Q yk ⟨j, hjn⟩ b (by simp only; omega), mul_zero, realPart_zero]
      ring

end
end ArtinGaloisProofs.LeftColumnCoordinates
