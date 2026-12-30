import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Levi.TransposeInverse

open Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

theorem lv_dg_val_eq_diagonal_prod (hr : Rel R n) (hw : St_row) (t : Fin n → Rˣ) :
    (lv (GeneralLinearForms.SymmetricFunctions.dg t)).val = diagonal fun A => ∏ i ∈ (ix n).symm A, (t i).val := by
  rw [leviEmbedding_val₂ hr hw]
  apply uniq hw (gh (GeneralLinearForms.SymmetricFunctions.dg t : GL (Fin n) R).val)
  · rw [leviMatrix_row_empty hr hw]
    funext B
    by_cases hB : B = oo n
    · subst hB; simp
    · simp [hB, Ne.symm hB]
  · exact M_int hr hw _
  · intro i
    have hg : gh (GeneralLinearForms.SymmetricFunctions.dg t : GL (Fin n) R).val i = (t i : R) • fM R i := by
      show lc (fM R) ((diagonal fun i => (t i : R)) i) = _
      simp [lc, diagonal_apply, ite_smul]
    rw [hg, mul_smul_comm]
    ext A B
    rw [mul_diagonal, Matrix.smul_apply, diagonal_mul, smul_eq_mul]
    simp only [fM, of_apply]
    split_ifs with hc
    · rw [hc.2, Finset.prod_insert hc.1]; ring
    · simp

theorem gh_one_add_single (i j : Fin n) (y : R) (k : Fin n) :
    gh (1 + single i j y : Matrix (Fin n) (Fin n) R) k = fM R k + if k = i then y • fM R j else 0 := by
  show lc (fM R) ((1 + single i j y : Matrix (Fin n) (Fin n) R) k) = _
  have e : (1 + single i j y : Matrix (Fin n) (Fin n) R) k = Pi.single k 1 + if k = i then Pi.single j y else 0 := by
    funext l
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Pi.add_apply, Pi.single_apply, ite_apply,
      Pi.zero_apply]
    split_ifs <;> subst_vars <;> simp_all
  rw [e, lc_add, lc_single]
  split_ifs
  · simp [lc, Pi.single_apply]
  · rw [lc_zero]

theorem lv_elementary_val_eq_one_add_smul (hr : Rel R n) (hw : St_row) (h : GL (Fin n) R) (i j : Fin n) (y : R) (hij : i ≠ j)
    (hv : h.val = 1 + single i j y) : (lv h).val = 1 + y • (eM R i * fM R j) := by
  rw [leviEmbedding_val₂ hr hw, hv]
  apply uniq hw (gh (1 + single i j y : Matrix (Fin n) (Fin n) R))
  · rw [leviMatrix_row_empty hr hw]
    funext l
    simp [Matrix.mul_apply, hr.vacuumVectorRelations.1 i, Matrix.one_apply, Pi.single_apply, eq_comm]
  · exact M_int hr hw _
  · intro k
    rw [gh_one_add_single]
    have hfe : fM R k * eM R i = (if i = k then 1 else 0) - eM R i * fM R k := by
      rw [← hr.ef i k, add_sub_cancel_left]
    have hkj : fM R k * fM R j = -(fM R j * fM R k) := by
      rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact (hr.ff j k).1
    have hjj : fM R j * fM R j = 0 := (hr.ff j j).2
    by_cases hk : k = i
    · subst hk
      rw [if_pos rfl]
      have h3 : fM R k * (eM R k * fM R j) = fM R j - eM R k * (fM R k * fM R j) := by
        rw [← mul_assoc, hfe, if_pos rfl, sub_mul, one_mul, mul_assoc]
      simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, smul_add, mul_assoc, h3, hkj,
        hjj, mul_zero, smul_zero, add_zero, mul_neg, sub_neg_eq_add]
      abel
    · rw [if_neg hk, add_zero]
      have h3 : fM R k * (eM R i * fM R j) = -(eM R i * (fM R k * fM R j)) := by
        rw [← mul_assoc, hfe, if_neg (Ne.symm hk), zero_sub, neg_mul, mul_assoc]
      simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, h3, hkj, mul_neg,
        neg_neg]

end GeneralLinearForms.Proofs₂.SpinorLeviSubgroup
