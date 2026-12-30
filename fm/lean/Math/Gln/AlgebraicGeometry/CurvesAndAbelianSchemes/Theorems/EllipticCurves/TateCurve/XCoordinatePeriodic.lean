import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.PointSeries
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurve.PointXPeriodic

open TateCurve
open scoped NNReal
theorem TateCurve.pointX_q_mul {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u : K} (hq0 : q ≠ 0) : pointX q (q * u) = pointX q u := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_pointX_q_mul.solution
