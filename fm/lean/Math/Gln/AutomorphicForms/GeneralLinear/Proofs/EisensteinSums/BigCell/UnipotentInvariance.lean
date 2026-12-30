import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Sections.ParabolicEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Unfolding.ColumnTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (mu um_mu_cancel blockDiag_mul₄ blockDiag_one₃ exists_blockDiag_mul_unipotent_eq)
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_add)

variable {R : Type} [CommRing R] {i l : ℕ}

def mx (X : Matrix (Fin l) (Fin i) R) : Blk (i + l) l → R := fun q => X ⟨q.1.1.val, q.2.1⟩ ⟨q.1.2.val - l, by have := q.1.2.2; have := q.2.2; omega⟩
theorem xm_mx_cancel (X : Matrix (Fin l) (Fin i) R) : xm (mx X) = X := by
  ext r s; simp [xm, mx, val_eC_inl, val_eC_inr]
theorem par_mul (u u' : Blk (i + l) i → R) (a a' : GL (Fin i) R) (d d' : GL (Fin l) R) : ∃ u'' : Blk (i + l) i → R, uni u * bl a d * (uni u' * bl a' d') = uni u'' * bl (a * a') (d * d') := by
  obtain ⟨w, hw⟩ := exists_blockDiag_mul_unipotent_eq a d u'
  refine ⟨u + w, ?_⟩
  rw [uni_add, blockDiag_mul₄]
  calc uni u * bl a d * (uni u' * bl a' d') = uni u * (bl a d * uni u') * bl a' d' := by group
    _ = _ := by rw [hw]; group
theorem par_inv (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R) : ∃ u'' : Blk (i + l) i → R, (uni u * bl a d)⁻¹ = uni u'' * bl a⁻¹ d⁻¹ := by
  obtain ⟨w, hw⟩ := exists_blockDiag_mul_unipotent_eq a⁻¹ d⁻¹ (-u)
  refine ⟨w, ?_⟩
  rw [← hw, _root_.mul_inv_rev]
  have i1 : (uni u : GL (Fin (i + l)) R)⁻¹ = uni (-u) := by
    rw [inv_eq_iff_mul_eq_one, ← uni_add]; simp [unipotentBlock_zero]
  have i2 : (bl a d)⁻¹ = bl a⁻¹ d⁻¹ := by
    rw [inv_eq_iff_mul_eq_one, ← blockDiag_mul₄]; simp [blockDiag_one₃]
  rw [i1, i2]
theorem blockWeyl_inv_val : ((wb i l : GL (Fin (i + l)) R)⁻¹).val = reindex (eC i l) finSumFinEquiv (fromBlocks 0 1 1 0) := by
  have : (wb i l : GL (Fin (i + l)) R).val * reindex (eC i l) finSumFinEquiv (fromBlocks 0 1 1 0) = 1 := by
    rw [blockWeyl_val]
    simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
    simp
  exact (Units.inv_eq_of_mul_eq_one_right this)
theorem cell_of (γ : GL (Fin (i + l)) R) (A : Matrix (Fin i) (Fin l) R) (B : Matrix (Fin i) (Fin i) R) (d : GL (Fin l) R) (D : Matrix (Fin l) (Fin i) R)
    (h : γ.val = reindex finSumFinEquiv (eC i l) (fromBlocks A B d.val D)) : ∃ a : GL (Fin i) R, γ = uni (mu (A * d.inv)) * bl a d * wb i l * uni (mx (d.inv * D)) := by
  have i1 : (uni (mu (A * d.inv)) : GL (Fin (i + l)) R)⁻¹ = uni (-mu (A * d.inv)) := by
    rw [inv_eq_iff_mul_eq_one, ← uni_add]; simp [unipotentBlock_zero]
  have i2 : (uni (mx (d.inv * D)) : GL (Fin (i + l)) R)⁻¹ = uni (-mx (d.inv * D)) := by
    rw [inv_eq_iff_mul_eq_one, ← uni_add]; simp [unipotentBlock_zero]
  have n1 : um (-mu (A * d.inv)) = -(A * d.inv) := by
    have : um (-mu (A * d.inv)) = -um (mu (A * d.inv)) := by ext r s; simp [um]
    rw [this, um_mu_cancel]
  have n2 : xm (-mx (d.inv * D)) = -(d.inv * D) := by
    have : xm (-mx (d.inv * D)) = -xm (mx (d.inv * D)) := by ext r s; simp [xm]
    rw [this, xm_mx_cancel]
  set N : GL (Fin (i + l)) R := (uni (mu (A * d.inv)))⁻¹ * γ * (uni (mx (d.inv * D)))⁻¹ * (wb i l)⁻¹ with hN
  have hv : N.val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (B - A * d.inv * D) 0 0 d.val) := by
    rw [hN, i1, i2, Units.val_mul, Units.val_mul, Units.val_mul, unipotent_val_eq_reindex_fromBlocks, unipotent_val_eq_reindex_swap_fromBlocks, blockWeyl_inv_val, h, n1, n2]
    simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
    congr 1
    have q1 : A * d.inv * d.val = A := by rw [Matrix.mul_assoc, d.inv_val, Matrix.mul_one]
    have q2 : d.val * (d.inv * D) = D := by rw [← Matrix.mul_assoc, d.val_inv, Matrix.one_mul]
    simp [q1, q2, sub_eq_add_neg, Matrix.mul_assoc]
  have hu : IsUnit (B - A * d.inv * D).det := by
    have h1 : IsUnit N.val.det := (Matrix.isUnit_iff_isUnit_det _).1 N.isUnit
    rw [hv, det_reindex_self, det_fromBlocks_zero₂₁] at h1
    exact isUnit_of_mul_isUnit_left h1
  refine ⟨(B - A * d.inv * D).nonsingInvUnit hu, ?_⟩
  have e : N = bl ((B - A * d.inv * D).nonsingInvUnit hu) d := by
    apply Units.ext; rw [hv]; rfl
  rw [← e, hN]; group
theorem ex_uni (hm : St_mat) (hw : WeylConjugateBlockSwap) (hu : UnipotentColumnIdentities) (y : GL (Fin (i + l)) R) (hy : Uni y) (ξ : Blk (i + l) l → R) :
    ∃ (a : GL (Fin i) R) (d : GL (Fin l) R) (ξ' : Blk (i + l) l → R), wb i l * uni ξ * y = bl a d * (wb i l * uni ξ') := by
  have key : ∀ t j (y : GL (Fin (i + l)) R), i + l ≤ j + t → IsUnipotentTrivialColumns₂ j y → ∀ ξ : Blk (i + l) l → R, ∃ (a : GL (Fin i) R) (d : GL (Fin l) R) (ξ' : Blk (i + l) l → R), wb i l * uni ξ * y = bl a d * (wb i l * uni ξ') := by
    intro t
    induction t with
    | zero =>
      intro j y hj hz ξ
      have : y = 1 := (((hm R (i + l)).z0 y).2.2.2.1).1 ⟨hz.1, fun r s _ hne => hz.2 r s (by have := s.2; omega) hne⟩
      exact ⟨1, 1, ξ, by rw [this, blockDiag_one₃]; simp⟩
    | succ t ih =>
      intro j y hj hz ξ
      by_cases hjn : i + l ≤ j
      · exact ih j y (by omega) hz ξ
      · obtain ⟨x, y', hy', rfl⟩ := (hm R (i + l)).zc j y hz
        obtain ⟨a, d, ξ₁, e1⟩ := ih (j + 1) y' (by omega) hy' ξ
        by_cases hjl : j < l
        · obtain ⟨d', hd⟩ := GeneralLinearForms.Proofs₂.BigCellUnfolding₂.blockWeyl_unipotent_mul_col_of_lt (i := i) hm hw hjl x
          refine ⟨a, d * d', GeneralLinearForms.Proofs₂.BigCellUnfolding₂.BlockRowShift j (by omega) x ξ₁ + ξ₁, ?_⟩
          rw [← mul_assoc, e1, mul_assoc, hd ξ₁, ← mul_assoc, ← blockDiag_mul₄, mul_one]
        · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjl)
          obtain ⟨a', ξ₂, ha⟩ := GeneralLinearForms.Proofs₂.BigCellUnfolding₂.blockWeyl_unipotent_mul_col_of_le hw hu (show j' < i by omega) x
          refine ⟨a * a', d, ξ₂ + (eU (l + j') (sh (by omega) ξ₁ x) + ξ₁), ?_⟩
          rw [← mul_assoc, e1, mul_assoc, ha ξ₁, ← mul_assoc, ← blockDiag_mul₄, mul_one]
  exact key (i + l) 0 y (by omega) (((hm R (i + l)).z0 y).2.1.1 hy) ξ

end GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
