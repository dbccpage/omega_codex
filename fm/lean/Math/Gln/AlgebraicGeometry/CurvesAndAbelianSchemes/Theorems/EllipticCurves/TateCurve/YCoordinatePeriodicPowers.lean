import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.PointSeries
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurve.PointYPowerPeriodic

open TateCurve
open scoped NNReal
theorem TateCurve.pointY_zpow_mul {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u : K} (hq0 : q ≠ 0) (n : ℤ) : pointY q (q ^ n * u) = pointY q u := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_pointY_zpow_mul.solution
