import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.MatrixFactorisation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowReductionRightSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

def XX (r t : 𝕜) (y : Fin l → 𝕜) : GL (Fin (l + 2)) 𝕜 := sg (l + 2) * uj 0 t y * tv 0 1 r
def LastRowMatrix₄ (r t : 𝕜) (y : Fin l → 𝕜) : Mx (l + 2) 𝕜 := Fin.snoc (α := fun _ => Fin (l + 2) → 𝕜) (ShiftedStandardRows : Fin (l + 1) → Fin (l + 2) → 𝕜) (RowChangeOfVariables (r, t, y))

theorem cyclicPermutation_mul_apply_add_two (M : Matrix (Fin (l + 2)) (Fin (l + 2)) 𝕜) (a b : Fin (l + 2)) : ((sg (l + 2) : GL (Fin (l + 2)) 𝕜).val * M) a b = M (finRotate (l + 2) a) b := by
  show (((1 : Matrix (Fin (l + 2)) (Fin (l + 2)) 𝕜).submatrix (finRotate (l + 2)) (Equiv.refl _)) * M) a b = _
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem val_eq_lastRowMatrix (r t : 𝕜) (y : Fin l → 𝕜) (ht : t ≠ 0) : (XX r t y).val = of (LastRowMatrix₄ r t y) := by
  ext a b
  unfold XX
  rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, cyclicPermutation_mul_apply_add_two, uj_zero_eq_gm_firstRowFactor, transvection_eq_gm_elementaryUnipotentFactor, gm_val _ (by rw [det_firstRowFactor]; exact ht), gm_val _ (by rw [det_elementaryUnipotentFactor]; exact one_ne_zero), row]
  refine Fin.lastCases ?_ (fun i => ?_) a
  · rw [finRotate_last]; simp [LastRowMatrix₄]
  · have : finRotate (l + 2) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [this]
    simp [LastRowMatrix₄, ShiftedStandardRows, Pi.single_apply, eq_comm]

theorem dtX (r t : 𝕜) (y : Fin l → 𝕜) (ht : t ≠ 0) : (dt (XX r t y)).val = (eps 𝕜 (l + 2)).val * t := by
  show (XX r t y).val.det = _
  unfold XX
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, uj_zero_eq_gm_firstRowFactor, transvection_eq_gm_elementaryUnipotentFactor, gm_val _ (by rw [det_firstRowFactor]; exact ht), gm_val _ (by rw [det_elementaryUnipotentFactor]; exact one_ne_zero), det_firstRowFactor, det_elementaryUnipotentFactor, mul_one]
  congr 1
  show ((1 : Matrix (Fin (l + 2)) (Fin (l + 2)) 𝕜).submatrix (finRotate (l + 2)) id).det = _
  rw [Matrix.det_permute, Matrix.det_one, mul_one, sign_finRotate]
  simp [eps]

theorem sum_mul_blockElement_inv_col_zero (r t : 𝕜) (y : Fin l → 𝕜) (ht : t ≠ 0) (w : Fin (l + 2) → 𝕜) : ∑ i, w i * (XX r t y)⁻¹.val i 0 = w 0 * (-r) + w 1 := by
  let v : Fin (l + 2) → 𝕜 := Fin.cons (-r) (Fin.cons 1 0 : Fin (l + 1) → 𝕜)
  have h1 : (XX r t y).val *ᵥ v = Pi.single 0 1 := by
    funext a
    rw [val_eq_lastRowMatrix r t y ht]
    show (LastRowMatrix₄ r t y a) ⬝ᵥ v = _
    refine Fin.lastCases ?_ (fun i => ?_) a
    · have e : LastRowMatrix₄ r t y (Fin.last (l + 1)) = RowChangeOfVariables (r, t, y) := by simp [LastRowMatrix₄]
      rw [e]
      have : (Fin.last (l + 1)) ≠ (0 : Fin (l + 2)) := by simp [Fin.ext_iff]
      rw [Pi.single_eq_of_ne this]
      simp only [dotProduct, Fin.sum_univ_succ, RowChangeOfVariables, v, Fin.cons_zero, Fin.cons_succ]
      simp
    · have e : LastRowMatrix₄ r t y i.castSucc = Pi.single i.succ 1 := by simp [LastRowMatrix₄, ShiftedStandardRows]
      rw [e, single_dotProduct, one_mul]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [v]
      · have : (j.succ.castSucc : Fin (l + 2)) ≠ 0 := by simp [Fin.ext_iff]
        rw [Pi.single_eq_of_ne this]; simp [v]
  have h2 : ∀ i, (XX r t y)⁻¹.val i 0 = v i := fun i => by
    have : (XX r t y)⁻¹.val *ᵥ ((XX r t y).val *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [h1] at this
    rw [← this]; simp
  simp_rw [h2]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [v]

end GeneralLinearForms.Proofs₂.RowReductionRightSide
