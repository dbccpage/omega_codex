import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.WeierstrassDefect
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurveEquation.DefectCoefficientOne

open TateCurve
open scoped NNReal
theorem TateCurve.defectCoeff_one {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {u : K} (hu0 : u ≠ 0) (hu1 : u ≠ 1) : defectCoeff u 1 = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_defectCoeff_one.solution
