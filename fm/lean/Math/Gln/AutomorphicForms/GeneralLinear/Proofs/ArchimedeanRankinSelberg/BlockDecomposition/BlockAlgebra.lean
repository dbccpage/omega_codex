import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.BlockMeasures

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.BlockMatrixDeterminants
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {i l : ℕ}

theorem lowerBlockUnipotent_val₂ (v : Fin l → Fin i → 𝕜) : (lo v).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 (of v) 1) := rfl
theorem lowerBlockUnipotent_inv_val₂ (v : Fin l → Fin i → 𝕜) : (lo v)⁻¹.val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 (-of v) 1) := rfl
theorem hiv (u : Fin i → Fin l → 𝕜) : (hi u).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (of u) 0 1) := rfl
theorem blockDiag_val_eq_fromBlocks₂ (a : GL (Fin i) 𝕜) (d : GL (Fin l) 𝕜) : (bl a d).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 0 d.val) := rfl

theorem det_lowerBlockUnipotent (v : Fin l → Fin i → 𝕜) : (lo v).val.det = 1 := by
  rw [lowerBlockUnipotent_val₂, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]; simp
theorem det_lowerBlockUnipotent_inv (v : Fin l → Fin i → 𝕜) : (lo v)⁻¹.val.det = 1 := by
  rw [lowerBlockUnipotent_inv_val₂, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]; simp
theorem det_upperBlockUnipotent (u : Fin i → Fin l → 𝕜) : (hi u).val.det = 1 := by
  rw [hiv, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]; simp
theorem det_blockTriangular_eq_mul (a : Mx i 𝕜) (y : Fin i → Fin l → 𝕜) (d : Mx l 𝕜) : (bm a y d).det = (of a).det * (of d).det := by
  unfold bm; rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

theorem main : OpenCellBlockIdentities := by
  intro 𝕜 _ i l u v
  refine ⟨fun m₁ m₂ => ⟨?_, ?_, ?_, ?_⟩, fun m₁ m₂ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold cL bq bm; rw [lowerBlockUnipotent_val₂]
    simp [Matrix.fromBlocks_multiply]
  · unfold cR bq bm; rw [lowerBlockUnipotent_inv_val₂]
    simp [Matrix.fromBlocks_multiply, sub_eq_neg_add]
    rw [show (of (-v) : Matrix (Fin l) (Fin i) 𝕜) = -of v from rfl]
    rw [Matrix.neg_mul, Matrix.neg_mul]
  · show (bm m₁ u m₂ * (lo v).val).det = _
    rw [Matrix.det_mul, det_lowerBlockUnipotent, det_blockTriangular_eq_mul, mul_one]
  · show ((lo v)⁻¹.val * bm m₁ u m₂).det = _
    rw [Matrix.det_mul, det_lowerBlockUnipotent_inv, det_blockTriangular_eq_mul, one_mul]
  · show bm m₁.val u m₂.val * (lo v).val = _
    rw [Units.val_mul, Units.val_mul, hiv, blockDiag_val_eq_fromBlocks₂]
    congr 1
    unfold bm
    simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]
    rfl
  · show (lo v)⁻¹.val * bm m₁.val u m₂.val = _
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    congr 1
    have h1 : (bl m₁⁻¹ m₂⁻¹)⁻¹ = bl m₁ m₂ := by
      rw [inv_eq_iff_mul_eq_one]
      apply Units.ext
      rw [Units.val_mul, blockDiag_val_eq_fromBlocks₂, blockDiag_val_eq_fromBlocks₂]
      simp [Matrix.fromBlocks_multiply]
    have h2 : (hi (of.symm (-(m₁⁻¹.val * of u))))⁻¹.val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (m₁⁻¹.val * of u) 0 1) := by
      show reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 (-of (of.symm (-(m₁⁻¹.val * of u)))) 0 1) = _
      simp
    rw [h1, h2, blockDiag_val_eq_fromBlocks₂]
    unfold bm
    simp [Matrix.fromBlocks_multiply, ← Matrix.mul_assoc]
    rfl
  · apply Units.ext
    show (bl m₁ m₂).val.det = m₁.val.det * m₂.val.det
    rw [blockDiag_val_eq_fromBlocks₂, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  · apply Units.ext; exact det_lowerBlockUnipotent v
  · apply Units.ext; exact det_upperBlockUnipotent u

end GeneralLinearForms.Proofs₂.BlockMatrixDeterminants
