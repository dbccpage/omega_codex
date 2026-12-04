import MUBFullBridge.PhysicalCellExclusion
import MUBFullBridge.MatrixEvidenceBinding
import MUBFullBridge.MatrixEvidenceRanges

/-!
# Gluing physical exclusion across the deposited arcs

The task is to select physical matrix evidence at a unit phase, on one of four
equal-sign components. Comparison is over the eight closed chart/component
arcs. Cost counts the 40,922 addressed cells, including their common endpoints.
-/
namespace MUBFullBridge.PhysicalCellExclusion
open QuaternionicBridge CompactCover MatrixEvidence MidpointBraRounding SingleRoundWitness
noncomputable section

/-- Producer ordering for the eight arc labels. -/
def ordinal (l : Fin 2) (neg : Bool) (c : CayleyChart) : Nat :=
  4*l.val + (if neg then 2 else 0) + (match c with | .east => 0 | .west => 1)

theorem ordinal_labels (l : Fin 2) (neg : Bool) (c : CayleyChart) :
    labels (ordinal l neg c) = (decide (l.val = 1),neg,c) := by
  fin_cases l <;> cases neg <;> cases c <;> rfl

/-- This term records which explicit numerical receipts still have to be supplied
to obtain an unconditional theorem on all four equal-sign circles. -/
def EveryPhysicalCell : Prop :=
  ∀ (l : Fin 2) (negative : Bool) (c : CayleyChart) (i : Nat) (r : Row),
    (arcFor l negative c).2.2.rows[i]? = some r →
      ∃ p, Checked (ordinal l negative c) i p r

/-- A complete collection of independently checked arc ranges gives exactly
the coverage term required by the physical exclusion theorem. -/
theorem everyPhysicalCell_of_ranges
    (a0 : RangeChecked l0PosEast.rows 0 0 5045)
    (a1 : RangeChecked l0PosWest.rows 1 0 5331)
    (a2 : RangeChecked l0NegEast.rows 2 0 5233)
    (a3 : RangeChecked l0NegWest.rows 3 0 4861)
    (a4 : RangeChecked l1PosEast.rows 4 0 5395)
    (a5 : RangeChecked l1PosWest.rows 5 0 4843)
    (a6 : RangeChecked l1NegEast.rows 6 0 5130)
    (a7 : RangeChecked l1NegWest.rows 7 0 5084)
    : EveryPhysicalCell := by
  intro l n c i r h
  fin_cases l <;> cases n <;> cases c
  · exact range_lookup a0 l0PosEast.row_count i r h
  · exact range_lookup a1 l0PosWest.row_count i r h
  · exact range_lookup a2 l0NegEast.row_count i r h
  · exact range_lookup a3 l0NegWest.row_count i r h
  · exact range_lookup a4 l1PosEast.row_count i r h
  · exact range_lookup a5 l1PosWest.row_count i r h
  · exact range_lookup a6 l1NegEast.row_count i r h
  · exact range_lookup a7 l1NegWest.row_count i r h

/-- Physical exclusion at a unit phase follows from one checked witness at every
address in the frozen scalar deposit. The overlap and both endpoints are included. -/
theorem unit_phase_exclusion (records : EveryPhysicalCell)
    (l : Fin 2) (negative : Bool) (u : ℂ) (hu : ‖u‖ = 1)
    (v : RayVector) (hv : Normalized v)
    (ho : ∀ m, innerH (equalSignRay (decide (l.val = 1)) negative m u) v = 0) :
    ¬ ∀ j, Unbiased (physicalMeasurement j) v := by
  obtain ⟨c,t,r,_,hphase,hin,hvalid,ht⟩ := unit_phase_has_checked_row l negative u hu
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hin
  obtain ⟨p,hc⟩ := records l negative c i r hi
  have hk := hc.key
  simp only [Payload.boundTo, Bool.and_eq_true, beq_iff_eq] at hk
  have harc : p.arc = ordinal l negative c := by tauto
  have hlab : labels p.arc = (decide (l.val = 1),negative,c) := by rw [harc, ordinal_labels]
  have hc' : Checked p.arc i p r := by rw [harc]; exact hc
  have htt : (midpoint r.lo : ℝ) ≤ t ∧ t ≤ (midpoint r.hi : ℝ) := by
    simpa [MidpointBraRounding.midpoint,parameter] using ht
  apply checked_cell_excludes p r hc' hvalid t htt v hv
  simpa only [hlab,hphase] using ho

/-- The first East interval excludes the physical candidate at every real
parameter of that interval using its own reconstructed matrix evidence. -/
theorem first_physical_interval (t : ℝ)
    (ht : (midpoint firstRow.lo : ℝ) ≤ t ∧ t ≤ (midpoint firstRow.hi : ℝ))
    (v : RayVector) (hv : Normalized v)
    (ho : ∀ m, innerH (equalSignRay false false m (cayley .east t)) v = 0) :
    ¬ ∀ j, Unbiased (physicalMeasurement j) v :=
  checked_cell_excludes firstPayload firstRow first_checked (by decide +kernel)
    t ht v hv ho

#print axioms first_physical_interval
#print axioms unit_phase_exclusion
end
end MUBFullBridge.PhysicalCellExclusion
