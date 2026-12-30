import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.BigCellSection

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums

variable {R : Type} [CommRing R] {i l : ℕ}

def eC (i l : ℕ) : Fin l ⊕ Fin i ≃ Fin (i + l) := finSumFinEquiv.trans (finCongr (add_comm l i))
theorem val_eC_inl (r : Fin l) : (eC i l (Sum.inl r)).val = r.val := by simp [eC]
theorem val_eC_inr (s : Fin i) : (eC i l (Sum.inr s)).val = l + s.val := by simp [eC]; omega
def um (u : Blk (i + l) i → R) : Matrix (Fin i) (Fin l) R := of fun r s => u ⟨(Fin.castAdd l r, Fin.natAdd i s), by simp⟩
def xm (x : Blk (i + l) l → R) : Matrix (Fin l) (Fin i) R := of fun r s => x ⟨(eC i l (Sum.inl r), eC i l (Sum.inr s)), by simp [val_eC_inl, val_eC_inr]⟩

theorem unipotent_val_eq_reindex_fromBlocks (u : Blk (i + l) i → R) : (uni u : GL (Fin (i + l)) R).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (um u) 0 1) := by
  ext r s
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
  show (1 + blk u : Matrix _ _ R) _ _ = _
  rcases r with r | r <;> rcases s with s | s <;> simp [blk, um, Matrix.one_apply, Fin.ext_iff] <;> (intros; omega)
theorem unipotent_val_eq_reindex_swap_fromBlocks (x : Blk (i + l) l → R) : (uni x : GL (Fin (i + l)) R).val = reindex (eC i l) (eC i l) (fromBlocks 1 (xm x) 0 1) := by
  ext r s
  obtain ⟨r, rfl⟩ := (eC i l).surjective r
  obtain ⟨s, rfl⟩ := (eC i l).surjective s
  show (1 + blk x : Matrix _ _ R) _ _ = _
  rcases r with r | r <;> rcases s with s | s <;> simp [blk, xm, Matrix.one_apply, val_eC_inl, val_eC_inr, Fin.ext_iff] <;> (intros; omega)
theorem blockWeyl_val : (wb i l : GL (Fin (i + l)) R).val = reindex finSumFinEquiv (eC i l) (fromBlocks 0 1 1 0) := by
  ext r s
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨s, rfl⟩ := (eC i l).surjective s
  show (1 : Matrix (Fin (i + l)) (Fin (i + l)) R) ((finAddFlip.trans (finCongr (add_comm l i))) _) _ = _
  rcases r with r | r <;> rcases s with s | s <;> simp [Matrix.one_apply, val_eC_inl, val_eC_inr, Fin.ext_iff]
  · intro h; omega
  · congr 1; apply propext; omega
  · intro h; omega
theorem bigCell_val_eq_fromBlocks (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R) (x : Blk (i + l) l → R) :
    (uni u * bl a d * wb i l * uni x : GL (Fin (i + l)) R).val = reindex finSumFinEquiv (eC i l) (fromBlocks (um u * d.val) (a.val + um u * d.val * xm x) d.val (d.val * xm x)) := by
  rw [Units.val_mul, Units.val_mul, Units.val_mul, unipotent_val_eq_reindex_fromBlocks, unipotent_val_eq_reindex_swap_fromBlocks, blockWeyl_val]
  show reindex finSumFinEquiv finSumFinEquiv _ * reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 0 d.val) * _ * _ = _
  simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp [Matrix.mul_assoc, add_comm]
theorem eq_of_um_eq {u u' : Blk (i + l) i → R} (h : um u = um u') : u = u' := by
  funext q
  have := congrFun (congrFun h ⟨q.1.1.val, q.2.1⟩) ⟨q.1.2.val - i, by have := q.1.2.2; have := q.2.2; omega⟩
  simp only [um, of_apply] at this
  convert this using 2 <;> (apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp) <;> (have := q.2.2; omega)
theorem eq_of_xm_eq {x x' : Blk (i + l) l → R} (h : xm x = xm x') : x = x' := by
  funext q
  have := congrFun (congrFun h ⟨q.1.1.val, q.2.1⟩) ⟨q.1.2.val - l, by have := q.1.2.2; have := q.2.2; omega⟩
  simp only [xm, of_apply] at this
  convert this using 2 <;> (apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [val_eC_inl, val_eC_inr]) <;> (have := q.2.2; omega)

end GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
