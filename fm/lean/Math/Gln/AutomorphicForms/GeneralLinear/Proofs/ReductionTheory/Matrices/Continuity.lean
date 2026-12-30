import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixMapContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ}

open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation

theorem col_inv (l : ℕ) (x : Fin l → R) : (col l x : GL (Fin n) R)⁻¹ = col l (-x) := by
  rw [inv_eq_iff_mul_eq_one, ← col_add, add_neg_cancel, col_zero]

theorem cont_col_val (l : ℕ) : Continuous fun x : Fin l → R => (col l x : GL (Fin n) R).val := by
  refine continuous_matrix fun a b => ?_
  have e : (fun x : Fin l → R => (col l x : GL (Fin n) R).val a b) = fun x => (if a = b then 1 else 0) +
      if h : a.val < l ∧ b.val = l then x ⟨a, h.1⟩ else 0 := funext fun x => col_apply l x a b
  rw [e]
  refine continuous_const.add ?_
  split_ifs with h
  · exact continuous_apply _
  · exact continuous_const

theorem cont_col (l : ℕ) : Continuous (col l : (Fin l → R) → GL (Fin n) R) := by
  rw [Units.continuous_iff]
  refine ⟨cont_col_val l, ?_⟩
  simp_rw [col_inv]
  exact (cont_col_val l).comp continuous_neg

theorem cont_up {l : ℕ} (h : l ≤ n) : Continuous (up h : GL (Fin l) R → GL (Fin n) R) := by
  unfold up
  refine Continuous.units_map _ ?_
  show Continuous fun g : Matrix (Fin l) (Fin l) R => (1 + inc R n l * (g - 1) * (inc R n l)ᵀ : Matrix (Fin n) (Fin n) R)
  exact continuous_const.add ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul continuous_const)

theorem continuous_diagonalGL₃ : Continuous (dg : (Fin n → Rˣ) → GL (Fin n) R) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun t : Fin n → Rˣ => (diagonal fun i => (t i : R) : Matrix (Fin n) (Fin n) R)
    exact Continuous.matrix_diagonal (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i))
  · show Continuous fun t : Fin n → Rˣ => (diagonal fun i => ((t i)⁻¹ : Rˣ).val : Matrix (Fin n) (Fin n) R)
    exact Continuous.matrix_diagonal (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i))

theorem main : St_mat → St_cont := fun _ _ _ _ _ l =>
  ⟨cont_col l, fun h => cont_up h, continuous_diagonalGL₃, fun a b => Units.continuous_val.matrix_elem a b⟩

end GeneralLinearForms.Proofs₂.MatrixMapContinuity
