import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.WeierstrassDefectCoefficients
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurveEquation.LineCoefficientsVanish

open TateCurve
theorem TateCurve.lineCoeff_eq_zero : ∀ N k : ℕ, 1 ≤ k → k ≤ N → lineCoeff N k = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_lineCoeff_eq_zero.solution
