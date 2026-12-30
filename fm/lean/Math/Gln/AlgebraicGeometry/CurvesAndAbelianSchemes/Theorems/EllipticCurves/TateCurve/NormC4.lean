import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.QSeries
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurve.NormCFour

open TateCurve NNReal
open scoped NNReal
namespace TateCurve
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {q : K}
theorem nnnorm_c4 (hq : ‖q‖₊ < 1) : ‖(curve q).c₄‖₊ = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_nnnorm_c4.solution
end TateCurve
