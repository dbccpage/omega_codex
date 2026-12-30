import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalPointsDefs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.EllipticCurves.DivisionPolynomials.WeierstrassOddTorsionCriterion
open scoped Classical
noncomputable section
namespace TotallyRealModularity.P.F

theorem divisionPolynomialRootTorsion_holds : DivisionPolynomialRootTorsion := by
  intro K _ W n x y h hΔ hn
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  exact WeierstrassCurve.Affine.Point.nsmul_some_eq_zero_iff_eval_prePsi W hn h

end TotallyRealModularity.P.F
