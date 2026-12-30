import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.TateCurve.PointSeries
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
namespace FermatProofs.TateCurveXSeries
open TateCurve
open scoped NNReal

theorem solution {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {w : K} (hw : ‖w‖₊ < 1) :
    HasSum (fun m : ℕ => ((m + 1 : ℕ) : K) * w ^ (m + 1)) (tateXTerm w) := by
  have hw' : ‖w‖ < 1 := hw
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hw').mul_left w
  have hfun : (fun m : ℕ => w * (((m + 1).choose 1 : ℕ) * w ^ m))
      = fun m : ℕ => ((m + 1 : ℕ) : K) * w ^ (m + 1) := by
    funext m; rw [Nat.choose_one_right]; ring
  have hval : w * (1 / (1 - w) ^ 2) = tateXTerm w := by rw [tateXTerm]; ring
  rw [hfun, hval] at h
  exact h
