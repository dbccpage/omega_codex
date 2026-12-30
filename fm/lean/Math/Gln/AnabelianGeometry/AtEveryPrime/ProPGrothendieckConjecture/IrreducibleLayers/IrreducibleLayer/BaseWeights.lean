import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.BaseWeights
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.PadicUnitTorsion


noncomputable section

namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem torsion_padicUnits_isOfFinOrder_iff_pow_mul_pred_eq_one_atEveryPrime (p2 : 2 ≤ p) (u : ℤ_[p]ˣ) : IsOfFinOrder u ↔ u ^ (p * (p - 1)) = 1 := isOfFinOrder_padicUnit_iff_pow_prime_mul_pred_eq_one u

end

end ProPGrothendieck.IR.SingleIrreducibleLayer
