import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.PointSeries
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurveEquation.NodalCubic

open TateCurve
open scoped NNReal
theorem TateCurve.nodalCubic_equation_tateXTerm_yfun {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {w : K} (hw1 : w ≠ 1) : yfun w ^ 2 + tateXTerm w * yfun w = tateXTerm w ^ 3 := by p2m_exact_reverting @_root_.FermatProofs.TateNodalCubic.solution
