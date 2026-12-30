import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.PointSeries
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurve.PowerSeriesX

open TateCurve
open scoped NNReal
theorem TateCurve.hasSum_tateXTerm {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {w : K} (hw : ‖w‖₊ < 1) : HasSum (fun m : ℕ => ((m + 1 : ℕ) : K) * w ^ (m + 1)) (tateXTerm w) := by p2m_exact_reverting @_root_.FermatProofs.TateCurveXSeries.solution
