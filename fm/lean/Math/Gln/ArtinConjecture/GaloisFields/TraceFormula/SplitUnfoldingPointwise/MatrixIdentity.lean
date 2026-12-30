import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfoldingPointwise.BlockIdentity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

theorem splitDelta_ne_zero : Q.dv ≠ 0 := by
  simp only [QS.dv]
  exact (map_ne_zero _).2 G.δne

theorem sX_eRS_eq_fromBlocks {n r : ℕ} (h : 2 * r < n) :
    Q.sX n r (Q.eRS n r) = (fromBlocks 1 0 (zeroPaddedRowBlock (m := n - 2 * r) ((2 * Q.dv) • (1 : Matrix (Fin r) (Fin r) Q.x.K))) 1).submatrix
      (e3 n r h.le) (e3 n r h.le) := by
  ext i j
  simp only [submatrix_apply, QS.sX, QS.eRS, of_apply, e3, Equiv.coe_fn_mk]
  split_ifs <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.one_apply, Matrix.zero_apply, zeroPaddedRowBlock, of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, smul_eq_mul,
    map_one, map_zero, mul_one, mul_zero] <;> (try split_ifs) <;>
    first | rfl | omega | (exfalso; omega) | (simp_all [Fin.ext_iff]; done) | (simp_all [Fin.ext_iff]; omega)

section dets
variable {K : Type} [Field K] {n r : ℕ}

theorem det_upperLeftBlockEmbed2 (h : 2 * r ≤ n) (a : Matrix (Fin r) (Fin r) K) : (upperLeftBlockEmbed₂ n a).det = a.det := by
  rw [upperLeftBlockEmbed2_eq_submatrix_fromBlocks h, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]; simp

theorem det_lowerRightBlockEmbed (h : 2 * r ≤ n) (a : Matrix (Fin r) (Fin r) K) : (lowerRightBlockEmbed n a).det = a.det := by
  rw [lowerRightBlockEmbed_eq_submatrix_fromBlocks h, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]; simp

theorem det_upperRightBlockUnipotent (h : 2 * r < n) (X : Matrix (Fin r) (Fin r) K) : (upperRightBlockUnipotent n X).det = 1 := by
  rw [upperRightBlockUnipotent_eq_submatrix_fromBlocks h, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]; simp

end dets

theorem mat_id {n r : ℕ} (h : 2 * r < n) (a₁ a₂ ub₁ ub₂ : Matrix (Fin r) (Fin r) Q.x.K)
    (h₁ : IsUnit a₁.det) (h₂ : IsUnit a₂.det) (hu₁ : IsUnit ub₁.det) (hu₂ : IsUnit ub₂.det)
    (P₁ P₂ : Matrix (Fin n) (Fin n) Q.x.K) (hP : IsUnit P₁.det) :
    (upperLeftBlockEmbed₂ n (ub₁ * ((-(2 * Q.dv)) • a₁)) * (lowerRightBlockEmbed n ub₂ * (upperRightBlockUnipotent n (((-(2 * Q.dv)) • a₁)⁻¹) * upperLeftBlockEmbed₂ n a₁⁻¹ * P₁)))⁻¹ *
        blockSwapMatrix n r * (upperLeftBlockEmbed₂ n (ub₂ * ((2 * Q.dv) • a₂)) * (lowerRightBlockEmbed n ub₁ * (upperRightBlockUnipotent n (((2 * Q.dv) • a₂)⁻¹) * upperLeftBlockEmbed₂ n a₂⁻¹ * P₂))) =
      P₁⁻¹ * Q.sX n r (Q.eRS n r) * P₂ := by
  set t : Q.x.K := 2 * Q.dv with ht
  have t0 : t ≠ 0 := mul_ne_zero two_ne_zero (splitDelta_ne_zero Q)
  set G₁ := upperLeftBlockEmbed₂ n (ub₁ * ((-t) • a₁)) * lowerRightBlockEmbed n ub₂ * upperRightBlockUnipotent n (((-t) • a₁)⁻¹) * upperLeftBlockEmbed₂ n a₁⁻¹ with hG₁
  set G₂ := upperLeftBlockEmbed₂ n (ub₂ * (t • a₂)) * lowerRightBlockEmbed n ub₁ * upperRightBlockUnipotent n ((t • a₂)⁻¹) * upperLeftBlockEmbed₂ n a₂⁻¹ with hG₂
  have e1 : upperLeftBlockEmbed₂ n (ub₁ * ((-t) • a₁)) * (lowerRightBlockEmbed n ub₂ * (upperRightBlockUnipotent n (((-t) • a₁)⁻¹) * upperLeftBlockEmbed₂ n a₁⁻¹ * P₁)) = G₁ * P₁ := by
    simp only [hG₁, Matrix.mul_assoc]
  have e2 : upperLeftBlockEmbed₂ n (ub₂ * (t • a₂)) * (lowerRightBlockEmbed n ub₁ * (upperRightBlockUnipotent n ((t • a₂)⁻¹) * upperLeftBlockEmbed₂ n a₂⁻¹ * P₂)) = G₂ * P₂ := by
    simp only [hG₂, Matrix.mul_assoc]
  have hk := key h t t0 a₁ a₂ ub₁ ub₂ h₁ h₂
  rw [← sX_eRS_eq_fromBlocks Q h] at hk
  have hG : IsUnit G₁.det := by
    simp only [hG₁, det_mul, det_upperLeftBlockEmbed2 h.le, det_lowerRightBlockEmbed h.le, det_upperRightBlockUnipotent h, mul_one]
    refine ((hu₁.mul ?_).mul hu₂).mul ?_
    · rw [det_smul]; exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 (neg_ne_zero.2 t0))).mul h₁
    · exact Matrix.isUnit_nonsing_inv_det a₁ h₁
  have hk' : G₁ * Q.sX n r (Q.eRS n r) = blockSwapMatrix n r * G₂ := hk
  rw [e1, e2, Matrix.mul_inv_rev]
  calc P₁⁻¹ * G₁⁻¹ * blockSwapMatrix n r * (G₂ * P₂) = P₁⁻¹ * G₁⁻¹ * (blockSwapMatrix n r * G₂) * P₂ := by simp only [Matrix.mul_assoc]
    _ = P₁⁻¹ * G₁⁻¹ * (G₁ * Q.sX n r (Q.eRS n r)) * P₂ := by rw [hk']
    _ = P₁⁻¹ * (G₁⁻¹ * G₁) * Q.sX n r (Q.eRS n r) * P₂ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]

end ArtinGaloisProofs.SplitUnfolding
