import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
  Formalization of the QM-GR Anomalon Spec
-/

def qm_weight (t : Real) : Real := Real.exp (-3.0 * t)
def gr_weight (t : Real) : Real := t ^ 2

theorem qm_quantum_dominates : qm_weight 0 = 1 := by
  dsimp [qm_weight]
  have h : -3.0 * 0 = (0 : Real) := by norm_num
  rw [h]
  exact Real.exp_zero

theorem gr_quantum_vanishes : gr_weight 0 = 0 := by
  dsimp [gr_weight]
  norm_num

theorem gr_classical_dominates : gr_weight 1 = 1 := by
  dsimp [gr_weight]
  norm_num
