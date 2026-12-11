import Aleph.«0.4.1.10.2.DualWitnessXi»

#print axioms Aleph.ConditionalDensity.nsum
#print axioms Aleph.ConditionalDensity.weightSum
#print axioms Aleph.ConditionalDensity.mass
#print axioms Aleph.ConditionalDensity.sumSq
#print axioms Aleph.ConditionalDensity.dotp
#print axioms Aleph.ConditionalDensity.term
#print axioms Aleph.ConditionalDensity.slack
#print axioms Aleph.ConditionalDensity.linfOk
#print axioms Aleph.ConditionalDensity.xiIfZero
#print axioms Aleph.ConditionalDensity.admissible
#print axioms Aleph.ConditionalDensity.natCast_mul
#print axioms Aleph.ConditionalDensity.sq_nonneg
#print axioms Aleph.ConditionalDensity.add_nonneg_pair
#print axioms Aleph.ConditionalDensity.add_div_same
#print axioms Aleph.ConditionalDensity.cast_ne_zero
#print axioms Aleph.ConditionalDensity.div_self
#print axioms Aleph.ConditionalDensity.mass_eq_nsum
#print axioms Aleph.ConditionalDensity.weight_div
#print axioms Aleph.ConditionalDensity.weights_sum_to_one
#print axioms Aleph.ConditionalDensity.natAbs_neg
#print axioms Aleph.ConditionalDensity.mass_neg
#print axioms Aleph.ConditionalDensity.weight_sign_cross
#print axioms Aleph.ConditionalDensity.natAbs_nsmul
#print axioms Aleph.ConditionalDensity.mass_scale
#print axioms Aleph.ConditionalDensity.weight_scale_cross
#print axioms Aleph.ConditionalDensity.expand_gap
#print axioms Aleph.ConditionalDensity.cross_id
#print axioms Aleph.ConditionalDensity.sq_eq_zero
#print axioms Aleph.ConditionalDensity.nonneg_of_mul_pos_left
#print axioms Aleph.ConditionalDensity.cross_nonneg
#print axioms Aleph.ConditionalDensity.sumSq_nonneg
#print axioms Aleph.ConditionalDensity.cauchy_gap_nonneg
#print axioms Aleph.ConditionalDensity.trichotomy_unit
#print axioms Aleph.ConditionalDensity.term_nonneg
#print axioms Aleph.ConditionalDensity.slack_nonneg
#print axioms Aleph.ConditionalDensity.forced_sign
#print axioms Aleph.ConditionalDensity.dual_mass_at_least_one
#print axioms Aleph.ConditionalDensity.zero_mass_convention
#print axioms Aleph.ConditionalDensity.not_lt_of_gt
#print axioms Aleph.ConditionalDensity.primary_decrease_accepts
#print axioms Aleph.ConditionalDensity.primary_increase_rejects
#print axioms Aleph.ConditionalDensity.secondary_increase_rejects
#print axioms Aleph.ConditionalDensity.guardrail_rejects

#print axioms Aleph.ConditionalDensity.DensityLift.weight_nonneg
#print axioms Aleph.ConditionalDensity.DensityLift.entry_comm
#print axioms Aleph.ConditionalDensity.DensityLift.diagonal
#print axioms Aleph.ConditionalDensity.DensityLift.trace_one
#print axioms Aleph.ConditionalDensity.densityLift?_refuses_zero
#print axioms Aleph.ConditionalDensity.slack_eq_mass_sub_dot
#print axioms Aleph.ConditionalDensity.Saturation.signAt
#print axioms Aleph.ConditionalDensity.Saturation.dualMassBounds
#print axioms Aleph.ConditionalDensity.Saturation.squaredXi_upper
#print axioms Aleph.ConditionalDensity.squaredRayDistance?_bounds

namespace Aleph.ConditionalDensity.Checks

-- The paper's §5 pair witnesses saturation, not coordinate-order selection.
private theorem triangle : Saturation [1, 1, 1] [2, 1, 1] :=
  ⟨rfl, ⟨by decide, by decide, by decide, trivial⟩, by decide⟩

example : triangle.squaredXi (by decide) =
    ⟨2 / 3, [1 / 72, 1 / 72, 1 / 144]⟩ := by decide +kernel

-- Equal support/magnitudes on the support: 1/2 - 2 sqrt(1/16) = 0.
private theorem flat : Saturation [1, 1, 0] [4, 4, 0] :=
  ⟨rfl, ⟨by decide, by decide, by decide, trivial⟩, by decide⟩

example : flat.squaredXi (by decide) = ⟨1 / 2, [1 / 16, 0, 0]⟩ := by decide +kernel

example : ¬ Saturation [1, -1, 1] [2, 1, 1] := fun h =>
  (by decide : dotp [1, -1, 1] [2, 1, 1] ≠ (mass [2, 1, 1] : Int)) h.pairing

private def signed : DensityLift := ⟨[-2, 1, 0], by decide⟩
private def scaled : DensityLift := ⟨[-6, 3, 0], by decide⟩
private def negated : DensityLift := ⟨[2, -1, 0], by decide⟩

example : signed.entry ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨true, 2 / 9⟩ := by decide +kernel
example : signed.entry ⟨0, by decide⟩ ⟨2, by decide⟩ = ⟨false, 0⟩ := by decide +kernel
example : (List.finRange 3).all (fun i => (List.finRange 3).all
    (fun j => decide (signed.entry i j = scaled.entry i j))) = true := by decide +kernel
example : (List.finRange 3).all (fun i => (List.finRange 3).all
    (fun j => decide (signed.entry i j = negated.entry i j))) = true := by decide +kernel
example : (densityLift? [0, 0]).isNone = true := by decide +kernel

example : squaredRayDistance? [1, 0] [0, 2] = some 1 := by decide +kernel
example : squaredRayDistance? [1, 2] [-2, -4] = some 0 := by decide +kernel
example : squaredRayDistance? [2, 1, 1] [1, 1, 1] = some (1 / 9) := by decide +kernel
example : squaredRayDistance? [0, 0] [1, 0] = none := by decide +kernel
example : squaredRayDistance? [1] [1, 0] = none := by decide +kernel

-- Ratio gate is reserved for the Xi branch. Exact primary ties need no tolerances.
example : admissible 4 4 0 1 2 5 99 1 2 1 = true := by decide +kernel
example : admissible 4 4 0 1 4 2 99 1 2 1 = true := by decide +kernel
example : admissible 4 4 0 1 4 4 99 0 2 (1 / 2) = false := by decide +kernel
example : admissible 4 4 0 1 4 4 2 0 2 (1 / 2) = true := by decide +kernel

end Aleph.ConditionalDensity.Checks
