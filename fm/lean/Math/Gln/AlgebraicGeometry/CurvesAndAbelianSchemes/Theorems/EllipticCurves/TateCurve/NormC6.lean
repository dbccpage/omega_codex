import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.TateParameter
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurve.NormCSix

open scoped NNReal
open scoped NNReal in
theorem TateCurve.nnnorm_c_six {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {q : K} (hq : ‖q‖₊ < 1) :
    ‖(TateCurve.curve q).c₆‖₊ = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_nnnorm_c_six.solution
