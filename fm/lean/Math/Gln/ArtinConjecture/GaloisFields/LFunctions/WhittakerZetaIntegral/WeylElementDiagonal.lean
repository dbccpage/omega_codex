import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerZetaIntegral.DiagonalTranslation
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerZetaUnfolding
variable {x : LF} {n : ℕ}

theorem diagonalElement_mul₃ (a b : x.K) : dg (n := n) a * dg (n := n) b = dg (n := n) (a * b) := by
  unfold dg; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp

theorem diagonalElement_one : dg (n := n) (1 : x.K) = 1 := by
  unfold dg; rw [← Matrix.diagonal_one]; congr 1; funext i; split_ifs <;> rfl

theorem det_dg_ne_zero {b : x.K} (hb : b ≠ 0) : (dg (n := n) b).det ≠ 0 := by
  unfold dg; rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> simp [hb]

theorem diagonalElement_inv₂ {b : x.K} (hb : b ≠ 0) : (dg (n := n) b⁻¹)⁻¹ = dg (n := n) b := by
  refine Matrix.inv_eq_left_inv ?_
  rw [diagonalElement_mul₃, mul_inv_cancel₀ hb, diagonalElement_one]

theorem transpose_dg (b : x.K) : (dg (n := n) b)ᵀ = dg (n := n) b := by
  unfold dg; exact Matrix.diagonal_transpose _

theorem tilde_translate_diagonal (V : x.G n → ℂ) {b : x.K} (hb : b ≠ 0) :
    tilde (fun g => ev V (g.val * dg (n := n) b)) = fun g => ev (tilde V) (g.val * dg (n := n) b⁻¹) := by
  funext g
  have h1 : (g.val * dg (n := n) b⁻¹).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero (GeneralLinearGroup.det g).ne_zero (det_dg_ne_zero (inv_ne_zero hb))
  unfold tilde
  rw [ev_ev V _ _ (det_dg_ne_zero hb)]
  conv_rhs => rw [ev, dif_pos h1]
  congr 1
  simp only [Matrix.coe_units_inv]
  rw [GeneralLinearGroup.val_mkOfDetNeZero, Matrix.mul_inv_rev, diagonalElement_inv₂ hb,
    Matrix.transpose_mul, transpose_dg]
  ext a c
  simp [Matrix.mul_apply]

theorem extend_extend_mul_right {m : ℕ} (F : x.G m → ℂ) (N M : Matrix (Fin m) (Fin m) x.K) :
    ev (fun g => ev F (g.val * N)) M = ev F (M * N) := by
  by_cases hM : M.det ≠ 0
  · rw [ev, dif_pos hM]; rfl
  · have h2 : ¬ (M * N).det ≠ 0 := by
      rw [not_not] at hM ⊢; rw [Matrix.det_mul, hM, zero_mul]
    rw [ev, dif_neg hM, ev, dif_neg h2]

theorem weylMatrix_mul_dg (c : x.K) :
    (of fun a b : Fin n => if a.val < 1 then (if a = b then (1 : x.K) else 0) else
      if a.val + b.val + 1 = n + 1 then 1 else 0) * dg (n := n) c =
    dg (n := n) c * (of fun a b : Fin n => if a.val < 1 then (if a = b then (1 : x.K) else 0) else
      if a.val + b.val + 1 = n + 1 then 1 else 0) := by
  unfold dg
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [of_apply]
  have ha := a.isLt; have hb := b.isLt
  by_cases h1 : a.val < 1
  · by_cases h2 : a = b
    · subst h2
      have ha0 : a.val = 0 := by omega
      simp [ha0]
    · simp [h1, h2]
  · by_cases h3 : a.val + b.val + 1 = n + 1
    · have hb0 : b.val ≠ 0 := by omega
      have ha0 : a.val ≠ 0 := by omega
      simp [h1, h3, hb0, ha0]
    · have h3' : a.val + b.val ≠ n := by omega
      simp [h1, h3']

theorem wnm_one_mul_dg (F : x.G n → ℂ) (c : x.K) :
    partialLongWeylTranslate 1 (fun g => ev F (g.val * dg (n := n) c)) = fun g => ev (partialLongWeylTranslate 1 F) (g.val * dg (n := n) c) := by
  funext g
  unfold partialLongWeylTranslate
  rw [extend_extend_mul_right, extend_extend_mul_right, mul_assoc, mul_assoc, weylMatrix_mul_dg]

end ArtinGaloisProofs.WhittakerZetaUnfolding
