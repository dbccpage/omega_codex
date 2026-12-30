import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Blocks

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

section
variable {R R' : Type} [CommRing R] [CommRing R'] {i l n j : ℕ} (f : R →+* R')
theorem map_uni (u : Blk n j → R) : GeneralLinearGroup.map f (uni u : GL (Fin n) R) = uni (f ∘ u) := by
  apply Units.ext; ext a b
  show f ((1 + blk u : Matrix _ _ R) a b) = (1 + blk (f ∘ u) : Matrix _ _ R') a b
  simp only [Matrix.add_apply, Matrix.one_apply, blk, of_apply]
  split_ifs <;> simp
theorem map_blockDiagonal₃ (a : GL (Fin i) R) (d : GL (Fin l) R) : GeneralLinearGroup.map f (bl a d) = bl (GeneralLinearGroup.map f a) (GeneralLinearGroup.map f d) := by
  apply Units.ext; ext r s
  show f ((bl a d).val r s) = (bl (GeneralLinearGroup.map f a) (GeneralLinearGroup.map f d)).val r s
  simp only [bl, reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm r with r' | r' <;> rcases finSumFinEquiv.symm s with s' | s' <;> simp
theorem map_blockWeylElement : GeneralLinearGroup.map f (wb i l : GL (Fin (i + l)) R) = wb i l := by
  apply Units.ext; ext a b
  show f ((1 : Matrix _ _ R).submatrix _ _ a b) = (1 : Matrix _ _ R').submatrix _ _ a b
  simp only [submatrix_apply, Matrix.one_apply]
  split_ifs <;> simp
theorem blockUnipotent_zero₆ : (uni (0 : Blk n j → R) : GL (Fin n) R) = 1 := by
  apply Units.ext; ext a b
  show (1 + blk (0 : Blk n j → R) : Matrix _ _ R) a b = _
  simp [blk]
theorem uni_add (x y : Blk n j → R) : (uni (x + y) : GL (Fin n) R) = uni x * uni y := by
  apply Units.ext
  show (1 + blk (x + y) : Matrix _ _ R) = (1 + blk x) * (1 + blk y)
  have : blk (x + y) = blk x + blk y := by
    ext a b; simp only [blk, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
  rw [this, add_mul, mul_add, mul_add, blk_mul]; simp only [mul_one, one_mul, add_zero]; abel
theorem blockDiag_one_one : (bl 1 1 : GL (Fin (i + l)) R) = 1 := by
  apply Units.ext
  show reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin i) (Fin i) R) 0 0 (1 : Matrix (Fin l) (Fin l) R)) = 1
  simp
theorem xm0 : xm (0 : Blk (i + l) l → R) = 0 := by ext r s; simp [xm]
theorem exists_apply_eq_xm (ξ : Blk (i + l) l → R) (p : Blk (i + l) l) : ∃ r s, ξ p = xm ξ r s := by
  refine ⟨⟨p.1.1.val, p.2.1⟩, ⟨p.1.2.val - l, by have := p.1.2.isLt; have := p.2.2; omega⟩, ?_⟩
  show ξ p = ξ _
  congr 1
  apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
  · simp [val_eC_inl]
  · have := p.2.2; simp [val_eC_inr]; omega
theorem bottom (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R) (κ : GL (Fin (i + l)) R) (ξ : Blk (i + l) l → R)
    (h : uni u * bl a d * wb i l * uni (0 : Blk (i + l) l → R) * κ = wb i l * uni ξ) :
    fromCols 1 (xm ξ) = d.val * (of fun r c => κ.val (eC i l (Sum.inl r)) (eC i l c) : Matrix (Fin l) (Fin l ⊕ Fin i) R) := by
  have h1 : wb i l * uni ξ = uni (0 : Blk (i + l) i → R) * bl 1 1 * wb i l * uni ξ := by simp [blockUnipotent_zero₆, blockDiag_one_one]
  have hv := congrArg Units.val h
  rw [h1, Units.val_mul, bigCell_val_eq_fromBlocks, bigCell_val_eq_fromBlocks] at hv
  ext r c
  have := congrFun (congrFun hv (finSumFinEquiv (Sum.inr r))) (eC i l c)
  rw [Matrix.mul_apply, ← (eC i l).sum_comp] at this
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, xm0, Matrix.mul_zero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at this
  rw [Matrix.mul_apply]
  simp only [of_apply]
  rw [this]
  rcases c with c | c <;> simp
end

variable {k : Type} [Field k] [NumberField k] {i l n : ℕ}
theorem int_det (hb : St_bas) (v : Pl k) (A : Matrix (Fin l) (Fin l) (v.adicCompletion k)) (h : ∀ r c, ‖A r c‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [((hb k).nrm v _).1, Matrix.det_apply]
  refine Subring.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  exact Subring.zsmul_mem _ (Subring.prod_mem _ fun c _ => (((hb k).nrm v _).1).1 (h _ _)) _
theorem loc_off (hmin : EisensteinSums.St_min) (hb : St_bas) (v : Pl k) (u : Blk (i + l) i → v.adicCompletion k) (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin l) (v.adicCompletion k))
    (κ : GL (Fin (i + l)) (v.adicCompletion k)) (hκ : ∀ r c, ‖κ.val r c‖ ≤ 1) (ξ : Blk (i + l) l → v.adicCompletion k)
    (h : uni u * bl a d * wb i l * uni (0 : Blk (i + l) l → v.adicCompletion k) * κ = wb i l * uni ξ) : 1 ≤ ‖d.val.det‖ ∧ ∀ p, ‖ξ p‖ ≤ ‖d.val.det‖ := by
  obtain ⟨h1, h2⟩ := hmin _ i l d.val (xm ξ) _ (bottom u a d κ ξ h)
  constructor
  · have := congrArg norm h1
    rw [norm_one, norm_mul] at this
    rw [this]
    exact mul_le_of_le_one_right (norm_nonneg _) (int_det hb v _ fun r c => hκ _ _)
  · intro p
    obtain ⟨r, s, e⟩ := exists_apply_eq_xm ξ p
    rw [e, h2 r s, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (int_det hb v _ fun r c => hκ _ _)

end GeneralLinearForms.Proofs₂.EisensteinFiniteSeries
