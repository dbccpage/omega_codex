import MUBFullBridge.CellWitnessCoordinates
import MUBFullBridge.PhysicalTraceEvaluation
import MUBFullBridge.CubicResidualSound
import MUBFullBridge.RoundChecksFromTables

/-!
# Physical exclusion on a closed cell

The numerical terms refer to one addressed witness, including the fixed
measurement frame, the rounded trace and quadrics, and the residual of the
cubic multiplier. The candidate is a normalized right-quaternionic six-vector.
-/
namespace MUBFullBridge.PhysicalCellExclusion
open WitnessStages QuaternionicBridge CompactCover MatrixEvidence CellIndexTransport
open CellWitnessCoordinates SingleRoundWitness MidpointBraRounding ExteriorPerturbation
open PhysicalCubicWitness CubicResidualSound
open scoped Matrix.Norms.L2Operator

noncomputable section

private theorem trace_at (p : Payload) (z : CVec (Fin 12)) :
    ((decoded scale (gridT p.t)).toEuclideanLin z) 0 = traceEval (storedT p) z := by
  change (∑ j, decoded scale (gridT p.t) 0 j * z j) = _
  unfold traceEval
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply Complex.ext <;> simp [decoded, atScale, gridT, storedT, gaussAt, WitnessMatrixBounds.point,
    Complex.div_natCast_re, Complex.div_natCast_im]

private theorem quad_norm_reindex (p : Payload) (z : Fin 12 → ℂ) :
    coeffNorm (quadEval (storedQ p) z) = coeffNorm (quadEval (decoded scale (gridQ p.q)) z) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change coeffNorm (quadEval (storedQ p) z)^2 = coeffNorm (quadEval (decoded scale (gridQ p.q)) z)^2
  simp only [coeffNorm_sq]
  rw [← quadEquiv.sum_comp (fun f => ‖quadEval (storedQ p) z f‖^2)]
  apply Finset.sum_congr rfl
  intro f _
  simp only [quadEval, storedQ_entry, storedQ]

/-- For a fixed addressed numerical witness and every real parameter in its
closed cell, a unit candidate orthogonal to the equal-sign pair cannot be
unbiased to all twenty physical measurement rows. The trace comparison ranges
over these candidates at that phase and uses the normalized cubed trace cost. -/
theorem checked_cell_excludes (p : Payload) (r : Row) {idx : Nat}
    (hc : Checked p.arc idx p r) (hr : r.valid = true)
    (t : ℝ) (ht : (midpoint r.lo : ℝ) ≤ t ∧ t ≤ (midpoint r.hi : ℝ))
    (v : RayVector) (hv : Normalized v)
    (orth : ∀ m, innerH (equalSignRay (labels p.arc).1 (labels p.arc).2.1 m
      (cayley (labels p.arc).2.2 t)) v = 0) :
    ¬ ∀ j, Unbiased (physicalMeasurement j) v := by
  intro unbiased
  obtain ⟨hm,htRound,hqRound⟩ := roundChecks_of_tables hc
  obtain ⟨U,Y,a,b,z,ha,hb,hy,hz,heW,heV,hw,hv'⟩ :=
    coordinates p r hc hr hm t ht v hv orth unbiased
  let V₀ := numberedMinors (V p)
  let T := decoded scale (gridT p.t)
  have htrace := trace_row_change (W p) U V₀ Y T hw heW hv' heV (by
    change ‖traceMatrix * (exteriorMatrix (decoded scale (gridW p.w)) * decoded scale (gridV p.v)) -
      decoded scale (gridT p.t)‖ ≤ _
    exact traceRoundCheck_sound p htRound)
  have htrace' := trace_error_eval _ T z (trace_pulled_to_coordinates v hv U Y a b z ha hb hy)
    (htrace.trans (r.transport_bounds hr).2.2.1)
  rw [show (T.toEuclideanLin z) 0 = traceEval (storedT p) z from trace_at p z] at htrace'
  have hl : 1 - scalar r.dT*‖z‖ ≤ ‖traceEval (storedT p) z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (traceEval (storedT p) z)
    rw [norm_one] at h
    linarith only [h,htrace']
  have castZ : coeffNorm (fun j => z j) = ‖z‖ := rfl
  have hV : ‖V₀.toEuclideanLin z‖ ≤ (1+scalar r.gV)*‖z‖ :=
    (V₀.l2_opNorm_mulVec z).trans (mul_le_mul_of_nonneg_right hv' (norm_nonneg _))
  have hδ : ‖V₀.toEuclideanLin z - coordinateWedge a b‖ ≤ scalar r.eV * ‖z‖ := by
    have h := ((V₀-Y).l2_opNorm_mulVec z).trans (mul_le_mul_of_nonneg_right ((norm_sub_rev V₀ Y).le.trans heV) (norm_nonneg _))
    change ‖Matrix.toEuclideanLin (V₀-Y) z‖ ≤ _ at h
    rw [map_sub, LinearMap.sub_apply, hy] at h
    exact h
  have hq := quad_bound_on_physical (decoded scale (gridV p.v)) (decoded scale (gridQ p.q)) z a b
    (ev := scalar r.eV) (vnorm := 1+scalar r.gV) (rounding := 53/100000000000000)
    hV hδ (quadRoundCheck_sound p hqRound)
  rw [← quad_norm_reindex, castZ] at hq
  have hkey := hc.key
  simp only [Payload.boundTo, Bool.and_eq_true] at hkey
  have hlshape : p.l.shaped 12 70 = true := by tauto
  have hqshape : p.q.shaped 70 78 = true := by tauto
  have hupper := polynomial_trace_bound_of_checks p r hlshape hqshape hc.norms hc.residual z
    (hq.trans (mul_le_mul_of_nonneg_right (r.transport_bounds hr).2.2.2 (sq_nonneg _)))
  have n (k : Nat) : 0 ≤ scalar k := by unfold scalar; positivity
  obtain ⟨hpos,hstrict⟩ := r.real_trace_terms hr
  exact compact_physical_trace_contradiction (norm_nonneg _) hz (n _) (add_nonneg (n _) (mul_nonneg (n _) (n _)))
    hpos hl hupper hstrict

#print axioms checked_cell_excludes
end
end MUBFullBridge.PhysicalCellExclusion
