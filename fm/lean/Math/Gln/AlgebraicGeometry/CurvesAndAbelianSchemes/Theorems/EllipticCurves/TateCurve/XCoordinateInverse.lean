import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.PointSeries
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurve.PointXInverse

open TateCurve
open scoped NNReal
theorem TateCurve.pointX_inv {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u : K} (hq0 : q ≠ 0) (hu0 : u ≠ 0) (hu : ∀ n : ℤ, q ^ n * u ≠ 1) : pointX q u⁻¹ = pointX q u := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_pointX_inv.solution
