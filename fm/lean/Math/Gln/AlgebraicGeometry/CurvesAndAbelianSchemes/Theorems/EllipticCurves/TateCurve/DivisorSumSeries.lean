import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.PointSeries
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurve.DivisorSeries

open TateCurve
open scoped NNReal
theorem TateCurve.sOne_eq_tsum_tateXTerm {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q : K} (hq0 : q ≠ 0) (hq : ‖q‖₊ < 1) : s₁ q = ∑' n : ℕ, tateXTerm (q ^ (n + 1)) := by p2m_exact_reverting @_root_.FermatProofs.TateDivisorSeries.solution
