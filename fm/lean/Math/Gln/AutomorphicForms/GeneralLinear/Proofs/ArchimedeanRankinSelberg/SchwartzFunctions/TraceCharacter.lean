import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.SliceLemma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchwartzSliceAtZero
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {i l : ℕ}

theorem addChar_add_eq_mul (a b : 𝕜) : ek (a + b) = ek a * ek b := by
  unfold ek; rw [← Complex.exp_add]; congr 1; rw [map_add]; push_cast; ring
theorem addChar_zero₂ : ek (0 : 𝕜) = 1 := by unfold ek; simp

def trL {p q : ℕ} (y : Fin q → Fin p → 𝕜) : (Fin p → Fin q → 𝕜) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun x => 2 * Real.pi * dd 𝕜 * RCLike.re (of x * of y).trace
    map_add' := fun x x' => by
      show 2 * Real.pi * dd 𝕜 * RCLike.re ((of x + of x') * of y).trace = _
      rw [Matrix.add_mul, Matrix.trace_add, map_add]; ring
    map_smul' := fun c x => by
      show 2 * Real.pi * dd 𝕜 * RCLike.re ((c • of x) * of y).trace = _
      rw [Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re]; simp; ring }

theorem exp_trL_mul_I_eq_ek_trace {p q : ℕ} (y : Fin q → Fin p → 𝕜) (x : Fin p → Fin q → 𝕜) : exp (((trL y x : ℝ) : ℂ) * I) = ek (of x * of y).trace := by
  unfold ek
  congr 1
  show (((2 * Real.pi * dd 𝕜 * RCLike.re (of x * of y).trace : ℝ)) : ℂ) * I = _
  push_cast; ring

theorem trace_fourBlock_mul_fourBlock (A : Mx i 𝕜) (B : Fin i → Fin l → 𝕜) (C : Fin l → Fin i → 𝕜) (D : Mx l 𝕜) (a : Mx i 𝕜) (u : Fin i → Fin l → 𝕜) (d : Mx l 𝕜) :
    (of (bq A B C D) * of (bq a u 0 d)).trace = (of A * of a).trace + (of C * of u).trace + (of D * of d).trace := by
  have h : ∀ M : Matrix (Fin i ⊕ Fin l) (Fin i ⊕ Fin l) 𝕜, (M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).trace = M.trace := fun M => by
    simp only [trace, diag_apply, submatrix_apply]
    exact Equiv.sum_comp finSumFinEquiv.symm (fun s => M s s)
  unfold bq
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, h, fromBlocks_multiply]
  have h0 : (of (0 : Fin l → Fin i → 𝕜) : Matrix (Fin l) (Fin i) 𝕜) = 0 := rfl
  simp only [trace, Fintype.sum_sum_type, diag_apply, fromBlocks_apply₁₁, fromBlocks_apply₂₂, h0, Matrix.mul_zero, add_zero, Matrix.add_apply, Finset.sum_add_distrib, add_assoc]

theorem cL0 (h : OpenCellBlockIdentities) (m₁ : Mx i 𝕜) (u : Fin i → Fin l → 𝕜) (m₂ : Mx l 𝕜) : cL m₁ u 0 m₂ = bq m₁ u 0 m₂ := by
  rw [((h 𝕜 i l u 0).1 m₁ m₂).1]
  congr 1 <;> simp
theorem cR0 (h : OpenCellBlockIdentities) (m₁ : Mx i 𝕜) (u : Fin i → Fin l → 𝕜) (m₂ : Mx l 𝕜) : cR m₁ u 0 m₂ = bq m₁ u 0 m₂ := by
  rw [((h 𝕜 i l u 0).1 m₁ m₂).2.1]
  congr 1 <;> simp

end GeneralLinearForms.Proofs₂.SchwartzSliceAtZero
