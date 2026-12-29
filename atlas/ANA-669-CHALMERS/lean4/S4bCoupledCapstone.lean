import GR002.ConformalScaleDescent
import WitnessedDifference.JointLorentzianCausalSpinor

/-! Finite S4b checks for the metric fixtures and the reduced edge equation.
The executable replay supplies the oriented real-angle and algebraic enclosures. -/

set_option autoImplicit false

namespace Chalmers.S4b
open WitnessedDifference.JointLorentzianCausalSpinor in
def variedTable (offset : Q) : Shared1P3SimplicialLoop :=
  setSymEdge (uniform false true) (lo .a) (hi .b) (-3 + offset)

open WitnessedDifference.JointLorentzianCausalSpinor in
theorem fixture_inertia :
    hasLorentzianCellsB (variedTable (1 / 10)) = true ∧
    hasLorentzianCellsB (variedTable (1 / 5)) = true ∧
    hasTimelikeTracksB (variedTable (1 / 10)) = true ∧
    hasTimelikeTracksB (variedTable (1 / 5)) = true := by
  decide

open WitnessedDifference.JointLorentzianCausalSpinor in
theorem old_star_refuses_nonzero_offsets :
    starB (uniform false true) = true ∧
    starB (variedTable (1 / 10)) = false ∧
    starB (variedTable (1 / 5)) = false := by
  decide

open WitnessedDifference.JointLorentzianCausalSpinor in
theorem wrong_signature_refused : hasLorentzianCellsB (variedTable 3) = false := by
  decide

open GR002.ExactRat
open GR002.ConformalScaleDescent (q_mul_left_cancel)

def edgeResidual (gravity stress load : Q) : Q := gravity + load * stress

theorem balanced_load_stationary (g s : Q) (hs : s ≠ 0) :
    edgeResidual g s (-g / s) = 0 := by
  rw [edgeResidual, Q.div_def, Q.mul_assoc, Q.mul_comm s⁻¹ s,
      Q.mul_inv_cancel s hs, Q.mul_one, Q.add_neg_cancel]

theorem changed_load_moves_residual (g s a b : Q) (hs : s ≠ 0) (hab : a ≠ b)
    (ha : edgeResidual g s a = 0) : edgeResidual g s b ≠ 0 := by
  intro hb
  have hsum : g + a * s = g + b * s := ha.trans hb.symm
  have hprod := congrArg (-g + ·) hsum
  rw [Q.neg_add_cancel_left, Q.neg_add_cancel_left, Q.mul_comm a s, Q.mul_comm b s] at hprod
  exact hab (q_mul_left_cancel hs hprod)

#print axioms fixture_inertia
#print axioms old_star_refuses_nonzero_offsets
#print axioms wrong_signature_refused
#print axioms balanced_load_stationary
#print axioms changed_load_moves_residual

end Chalmers.S4b
