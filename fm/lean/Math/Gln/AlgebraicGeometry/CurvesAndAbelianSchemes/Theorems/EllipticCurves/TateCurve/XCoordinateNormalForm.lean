import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.PointSeries
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurve.PointXNormalForm

open TateCurve
open scoped NNReal
theorem TateCurve.pointX_normalForm {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q u : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) (hu0 : u ≠ 0) (hu : ∀ n : ℤ, q ^ n * u ≠ 1) : pointX q u = tateXTerm u + ∑' n : ℕ, (tateXTerm (q ^ (n + 1) * u) + tateXTerm (q ^ (n + 1) * u⁻¹) - 2 * tateXTerm (q ^ (n + 1))) := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_pointX_normalForm.solution
