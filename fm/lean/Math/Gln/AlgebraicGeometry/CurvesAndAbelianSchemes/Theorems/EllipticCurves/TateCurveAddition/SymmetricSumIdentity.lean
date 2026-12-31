import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.SymmetricAdditionIdentities
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.AdditionIdentityDefsKey
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.TateCurveAddition.SymmetricSum
attribute [-simp] WeierstrassCurve.Affine.Point.netCol_one WeierstrassCurve.Affine.Point.xOrZero_zero WeierstrassCurve.Affine.Point.netPairing_zero_right WeierstrassCurve.Affine.Point.ellipticNetTwoZero_some WeierstrassCurve.Affine.Point.netCol_zero WeierstrassCurve.Affine.Point.netPairing_zero_left WeierstrassCurve.Affine.Point.xOrZero_some WeierstrassCurve.Affine.Point.ellipticNetTwoZero_zero

theorem TateCurve.symAdd_sum_allParams_unconditional {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CharZero K] [DecidableEq K] [IsAlgClosed K] {q : K} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ∀ u v : K, TateCurve.AddParams q u v →
      (TateCurve.pointX q (u * v) + TateCurve.pointX q (u * v⁻¹)) * (TateCurve.pointX q u - TateCurve.pointX q v) ^ 2 =
        TateCurve.symSumNum q (TateCurve.pointX q u) (TateCurve.pointX q v) := by p2m_exact_reverting @_root_.FermatProofs.S_TateCurve_symAdd_sum_allParams_unconditional.solution
