import MUBFullBridge.PhysicalStageTransport
import MUBFullBridge.RowTransportBounds
import MUBFullBridge.WitnessCellKernel
import MUBFullBridge.SingleRoundMeasurements
import MUBFullBridge.MatrixEvidenceChecks

/-!
# Coordinates from finite matrix checks on a real cell

The stage matrices always refer to the same stored row. Bounds on these
finite inputs give corrected bases for the physical bra at every real phase
in the closed cell and for that bra's selected measurement equations.
-/
namespace MUBFullBridge.CellWitnessCoordinates
open CellIndexTransport QuaternionicBridge MidpointBraRounding CompactCover MatrixEvidence
open MeasurementFrame ExteriorPerturbation WitnessStages WitnessMatrixBounds SingleRoundWitness
open WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- A bound cell supplies 16 different measurement indices between zero and nineteen. -/
theorem selection_terms {p : Payload} {arc idx : Nat} {r : Row} (hc : p.boundTo arc idx r = true) :
    p.selected.length = 16 ∧ p.selected.Nodup ∧ ∀ k ∈ p.selected, k < 20 := by
  simp only [Payload.boundTo, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
  tauto

def selectedRows (p : Payload) {a i : Nat} {r : Row} (hc : p.boundTo a i r = true) : Fin 16 ↪ Fin 20 :=
  let h := selection_terms hc
  let pos (j : Fin 16) : Fin p.selected.length := ⟨j, by rw [h.1]; exact j.isLt⟩
  { toFun := fun j => ⟨p.selected.get (pos j), h.2.2 _ (List.get_mem ..)⟩
    inj' := fun j k he => by
      have hh := (List.nodup_iff_injective_get.mp h.2.1) (congrArg Fin.val he)
      exact Fin.ext (congrArg (fun x : Fin p.selected.length => x.val) hh) }

theorem selected_value (p : Payload) {a i : Nat} {r : Row} (hc : p.boundTo a i r = true) (j : Fin 16) :
    (selectedRows p hc j).val = (p.selected[j.val]?).getD 20 := by
  have h := selection_terms hc
  have hj : j.val < p.selected.length := by rw [h.1]; exact j.isLt
  simp [selectedRows, hj]

abbrev W (p : Payload) := eval scale (table p.w 12 8)
abbrev V (p : Payload) := eval scale (table p.v 28 12)

private theorem H_rounded_selected (p : Payload) {a i : Nat} {r : Row} (h : p.boundTo a i r = true) :
    (decoded scale (gridH p.h20)).submatrix (selectedRows p h) pairEquiv.symm = eval scale (selectedTable p) := by
  ext j k
  change point (p.h20.get (selectedRows p h j).val (pairSlot (pairEquiv.symm k)).val) / _ = _
  have hk : pairSlot (pairEquiv.symm k) = k := pairEquiv.apply_symm_apply k
  rw [hk, selected_value]
  rfl

theorem V_reindexed (p : Payload) : numberedMinors (V p) = decoded scale (gridV p.v) := rfl

private theorem stage_norms (p : Payload) (r : Row) (hW : firstCheck p r = true)
    (hV : secondCheck p r = true) :
    ‖W p‖ ≤ 1+scalar r.gW ∧ ‖V p‖ ≤ 1+scalar r.gV := by
  simp only [firstCheck, secondCheck, Bool.and_eq_true] at hW hV
  exact ⟨gram_op_upper _ (gramCheck_sound (by decide) hW.1.1.1.1),
    gram_op_upper _ (gramCheck_sound (by decide) hV.1.1.1.1)⟩

private theorem second_distance (p : Payload) (r : Row) {i : Nat} (hc : Checked p.arc i p r)
    (hr : r.valid = true) (hRound : measurementRoundCheck p = true)
    (U : Matrix (Fin 12) (Fin 8) ℂ) (he : ‖U-W p‖ ≤ scalar r.eW) :
    ‖numberedSelectedH U (selectedRows p hc.key) - eval scale (selectedTable p)‖ ≤ scalar r.dH := by
  let s := selectedRows p hc.key
  have hw := (stage_norms p r hc.stageOne hc.stageTwo).1
  have h := measured_rows_change frame MeasurementFrameRounding.roundedFrame (W p) U (decoded scale (gridH p.h20))
    s hw he frame_op_le_six MeasurementFrameRounding.frame_rounding_op_bound (measurementRoundCheck_sound p hRound)
  have hcap := h.trans (r.transport_bounds hr).1
  have hn := submatrix_norm ((frame * exteriorMatrix U - decoded scale (gridH p.h20)).submatrix s id)
    (Equiv.refl _) pairEquiv
  rw [← H_rounded_selected p hc.key]
  change ‖((frame*exteriorMatrix U - decoded scale (gridH p.h20)).submatrix s id).submatrix
    (Equiv.refl (Fin 16)).symm pairEquiv.symm‖ ≤ _
  exact hn.le.trans hcap

/-- Euclidean coordinates and transport costs for a normalized physical
candidate on a checked interval. The task is to recover coordinates in the
two exact kernels from the stored approximations. The comparison includes
each candidate meeting the orthogonality and measurement equations at that
phase. Costs are operator distance and the Euclidean norm of the recovered z. -/
theorem coordinates (p : Payload) (r : Row) {i : Nat} (hc : Checked p.arc i p r)
    (hr : r.valid = true) (hRound : measurementRoundCheck p = true)
    (t : ℝ) (ht : (midpoint r.lo : ℝ) ≤ t ∧ t ≤ (midpoint r.hi : ℝ))
    (v : RayVector) (hv : Normalized v)
    (ho : ∀ m, innerH (equalSignRay (labels p.arc).1 (labels p.arc).2.1 m
      (cayley (labels p.arc).2.2 t)) v = 0)
    (hu : ∀ j, Unbiased (physicalMeasurement j) v) :
    ∃ (U : Matrix (Fin 12) (Fin 8) ℂ) (Y : Matrix Pair8 (Fin 12) ℂ)
      (a b : CVec (Fin 8)) (z : CVec (Fin 12)),
      (numberedKet U).toEuclideanLin a = toLp 2 (ketOne v) ∧
      (numberedKet U).toEuclideanLin b = toLp 2 (ketTwo v) ∧
      Y.toEuclideanLin z = coordinateWedge a b ∧ ‖z‖ ≤ scalar r.z ∧
      ‖U-W p‖ ≤ scalar r.eW ∧ ‖Y - numberedMinors (V p)‖ ≤ scalar r.eV ∧
      ‖W p‖ ≤ 1+scalar r.gW ∧ ‖numberedMinors (V p)‖ ≤ 1+scalar r.gV := by
  have s₁ := physical_first_stage p r hr hc.stageOne hc.midpoint hc.delta ht
  obtain ⟨hsW,hA,U,hu₁,heW,hloW⟩ := stage_matrix _ _ (by positivity) s₁
  obtain ⟨hsV,hH,Y,hy₁,heV,hloV⟩ := stage_matrix _ _ (by positivity)
    (second_spanning_stage p r hr hc.stageTwo _ (second_distance p r hc hr hRound U heW))
  obtain ⟨a,b,z,ha,hb,hy,hz⟩ := numbered_coordinates p.arc t (selectedRows p hc.key) v hv ho
    (fun j => hu _) U Y hsW hsV hA hu₁ hloW hH hy₁ hloV
  have ⟨hw,hv'⟩ := stage_norms p r hc.stageOne hc.stageTwo
  exact ⟨U,numberedMinors Y,a,b,z,ha,hb,hy,hz.trans (r.transport_bounds hr).2.1,heW,
    (submatrix_norm (Y - V p) pairEquiv.symm (Equiv.refl _)).le.trans heV,
    hw, (submatrix_norm (V p) pairEquiv.symm (Equiv.refl _)).le.trans hv'⟩

#print axioms selection_terms
#print axioms selected_value
#print axioms V_reindexed
#print axioms coordinates
end
end MUBFullBridge.CellWitnessCoordinates
