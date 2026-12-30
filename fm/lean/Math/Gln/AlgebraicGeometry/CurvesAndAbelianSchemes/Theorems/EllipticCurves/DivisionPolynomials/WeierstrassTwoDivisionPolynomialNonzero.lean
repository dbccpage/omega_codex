import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.DivisionPolynomials.WeierstrassEllipticPsiTwoSqNeZero

theorem WeierstrassCurve.Psi2Sq_ne_zero_of_isElliptic {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic] : W.Ψ₂Sq ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.S_WeierstrassCurve_Psi2Sq_ne_zero_of_isElliptic.solution
