import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.WeierstrassDefect
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurveEquation.DefectCoefficientZero

open TateCurve
open scoped NNReal
theorem TateCurve.defectCoeff_zero {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {u : K} (hu1 : u ≠ 1) : defectCoeff u 0 = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_defectCoeff_zero.solution
