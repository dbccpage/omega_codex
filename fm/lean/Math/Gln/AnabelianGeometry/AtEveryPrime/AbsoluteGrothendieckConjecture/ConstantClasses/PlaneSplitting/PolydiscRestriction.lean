import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSplitting.PolydiscRestriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.GroupLikeElements

namespace AbsoluteGrothendieck.ConstantClassPlane.Lg
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.ConstantClassPlane.Rho Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) {L : LeafData s.S}
  (Y : leafFunctionData s.S L) {n : ℕ} (hn : L.n0 ≤ n)

theorem planeRestriction_monomial_zero₂_atEveryPrime (n : ℕ) (f : s.S.PS) : rhoAtEveryPrime s n (s.S.mono 0 f) = levelLeafSeriesToPlaneAtEveryPrime s n f := by
  rw [rho_mono_atEveryPrime]
  simp [W4Base.be, ex_zero]
include hn

theorem planeRestriction_C₂_atEveryPrime (a : s.G.CC) : rhoAtEveryPrime s n (Y.jt n (MvPowerSeries.C a)) = kC a := by
  rw [Y.jt_C n hn, planeRestriction_monomial_zero₂_atEveryPrime, levelLeafSeriesToPlaneAtEveryPrime, leafSeriesToPlane_C]

theorem planeRestriction_coordinate_eq_mul_X_atEveryPrime : rhoAtEveryPrime s n (Y.jt n Y.sF) = kC (firstGaussVariable₂AtEveryPrime s) * PowerSeries.X := by
  rw [Y.levelRestriction_leafCoord n hn, planeRestriction_monomial_zero₂_atEveryPrime, map_mul, levelLeafSeriesToPlaneAtEveryPrime, leafSeriesToPlane_C, levelLeafSeriesToPlane_X0, ← mul_assoc, ← map_mul]
  congr 2
  show _ * ((p : s.G.CC) ^ n * firstGaussVariable₂AtEveryPrime s) = _
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)), one_mul]

theorem planeRestriction_mul_deriv_eq_planeEulerOperator_atEveryPrime {f : s.S.PS} (hf : f ∈ tateAlgebraEqualRadius s.G.CC s.S.g (Y.rho n)) :
    rhoAtEveryPrime s n (Y.jt n (Y.sF * Y.ds f)) = PlaneEulerOperator (rhoAtEveryPrime s n (Y.jt n f)) := by
  rw [Y.jt_mul n hn _ (Y.leafCoord_mem _ (Y.rho_mem n)) _ (ds_mem_tateAlgebraEqualRadius (Y := Y) (Y.rho_mem n) hf), map_mul, planeRestriction_coordinate_eq_mul_X_atEveryPrime s Y hn,
    Y.levelRestriction_leafDeriv n hn f hf, planeEulerOperator_rho_atEveryPrime s Y n]

end

end AbsoluteGrothendieck.ConstantClassPlane.Lg
