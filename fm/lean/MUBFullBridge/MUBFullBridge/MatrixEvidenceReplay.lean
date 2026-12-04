import MUBFullBridge.MatrixEvidenceCell

/-! Kernel comparisons of the first cell's Gram defects, physical measurement
contraction, trace and Plücker coefficients, multiplier norm and cubic residual. -/
namespace MUBFullBridge.MatrixEvidence
open CompactCover
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

theorem first_gram_and_multiplier : firstPayload.normChecks firstRow = true := by decide +kernel

theorem first_measurement_rows : firstPayload.measurementsCheck = true := by decide +kernel

theorem first_trace_coefficients : firstPayload.traceCheck = true := by decide +kernel

theorem first_rounded_quadrics : firstPayload.quadCheck = true := by decide +kernel

theorem first_cubic_residual : firstPayload.residualCheck firstRow = true := by decide +kernel

/-- Adding a full fixed-point unit to the first matrix entry breaks the Gram comparison. -/
theorem first_rejects_changed_w :
    let w := firstPayload.w
    let changed := Dense.fromRows w.rows w.cols (w.data.modify 0 (fun row =>
      row.modify 0 (fun z => Gauss.add z (scale, 0))))
    sqrtCeilAt changed.gramSq scale firstRow.gW = false := by decide +kernel

end MUBFullBridge.MatrixEvidence
