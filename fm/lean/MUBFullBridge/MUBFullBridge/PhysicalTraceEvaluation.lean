import MUBFullBridge.PhysicalStageTransport
import MUBFullBridge.TraceAndMeasurementTransport

/-! Evaluation of the transported physical trace on the recovered coordinates. -/
namespace MUBFullBridge.CellIndexTransport
open WithLp
open QuaternionicBridge MeasurementFrame ExteriorPerturbation
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

theorem trace_agreement (p : Pair 12) : traceMatrix 0 p = traceEntry p :=
  (traceEntry_rule p).symm

theorem trace_pulled_to_coordinates (v : RayVector) (hv : Normalized v)
    (U : Matrix (Fin 12) (Fin 8) ℂ) (Y : Matrix Pair8 (Fin 12) ℂ)
    (a b : CVec (Fin 8)) (z : CVec (Fin 12))
    (ha : (numberedKet U).toEuclideanLin a = toLp 2 (ketOne v))
    (hb : (numberedKet U).toEuclideanLin b = toLp 2 (ketTwo v))
    (hz : Y.toEuclideanLin z = coordinateWedge a b) :
    ((traceMatrix*(exteriorMatrix U*Y)).toEuclideanLin z) 0 = 1 := by
  have hrow : (traceMatrix*exteriorMatrix U) 0 = projectedTraceRow (numberedKet U) := by
    funext p
    change (∑ ij, traceMatrix 0 ij * exteriorMatrix U ij p) = _
    simp_rw [trace_agreement, ← exterior_reindex U]
    exact trace_pullback (numberedKet U) p
  rw [← Matrix.mul_assoc]
  have hcompose : Matrix.toEuclideanLin ((traceMatrix * exteriorMatrix U) * Y) z =
      (traceMatrix * exteriorMatrix U).toEuclideanLin (Y.toEuclideanLin z) := by
    change toLp 2 (((traceMatrix*exteriorMatrix U)*Y) *ᵥ z) =
      toLp 2 ((traceMatrix*exteriorMatrix U) *ᵥ (Y *ᵥ z))
    rw [Matrix.mulVec_mulVec]
  rw [hcompose, hz]
  change (∑ p, (traceMatrix*exteriorMatrix U) 0 p * coordinateWedge a b p) = 1
  rw [hrow, projectedTrace_eval _ _ _ _ ha hb]
  exact_mod_cast (show rayNormSq v = 1 from hv)

theorem trace_error_eval (A T : Matrix (Fin 1) (Fin 12) ℂ) (z : CVec (Fin 12)) {d : ℝ}
    (hA : (A.toEuclideanLin z) 0 = 1) (hd : ‖A-T‖ ≤ d) :
    ‖1 - (T.toEuclideanLin z) 0‖ ≤ d * ‖z‖ := by
  have h := PiLp.norm_apply_le (Matrix.toEuclideanLin (A-T) z) (0 : Fin 1)
  have h₁ : ‖Matrix.toEuclideanLin (A-T) z‖ ≤ d*‖z‖ :=
    ((A-T).l2_opNorm_mulVec z).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [map_sub, LinearMap.sub_apply] at h h₁
  simpa only [PiLp.sub_apply, hA] using h.trans h₁

#print axioms trace_agreement
#print axioms trace_pulled_to_coordinates
#print axioms trace_error_eval
end
end MUBFullBridge.CellIndexTransport
