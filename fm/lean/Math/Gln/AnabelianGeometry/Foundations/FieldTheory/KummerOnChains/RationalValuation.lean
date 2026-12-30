import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerOnChains.ValuationLemmas

noncomputable section

namespace PadicSections
namespace G
namespace RationalFunctionValuationAtValue

open B HR Polynomial ChainInductionGaloisAction MoebiusCoordinateInTower

variable {k : Type} [Field k] {l n : ℕ} {a : Fin n → Option k}

theorem consts (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)) (c : k) :
    algebraMap k (MarkedLineTower l a) c ∈ W.1 := by
  rw [← cK_eq_algebraMap]; exact W.2.2 c

theorem val_rat_fin [IsAlgClosed k] (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a))
    (Z : MarkedLineTower l a) (c : k) (hZ : W.1.valuation (Z - algebraMap k (MarkedLineTower l a) c) < 1)
    (ha0 : Z - algebraMap k (MarkedLineTower l a) c ≠ 0) (P Q : k[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (x : MarkedLineTower l a)
    (hx : x * aeval Z Q = aeval Z P) :
    W.1.valuation x = W.1.valuation (Z - algebraMap k (MarkedLineTower l a) c) ^
      ((P.rootMultiplicity c : ℤ) - (Q.rootMultiplicity c : ℤ)) := by
  have h := congrArg W.1.valuation hx
  rw [map_mul, PolynomialValuationAtValue.val_fin W.1 (consts W) Z c hZ P hP,
    PolynomialValuationAtValue.val_fin W.1 (consts W) Z c hZ Q hQ] at h
  have h0 : W.1.valuation (Z - algebraMap k (MarkedLineTower l a) c) ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ h0)]
  exact h

theorem val_rat_inf [IsAlgClosed k] (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a))
    (Z : MarkedLineTower l a) (hZ : 1 < W.1.valuation Z) (P Q : k[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (x : MarkedLineTower l a)
    (hx : x * aeval Z Q = aeval Z P) :
    W.1.valuation x = W.1.valuation Z ^ ((P.natDegree : ℤ) - (Q.natDegree : ℤ)) := by
  have h := congrArg W.1.valuation hx
  rw [map_mul, PolynomialValuationAtValue.val_inf W.1 (consts W) Z hZ P hP,
    PolynomialValuationAtValue.val_inf W.1 (consts W) Z hZ Q hQ] at h
  have h0 : W.1.valuation Z ≠ 0 := ne_of_gt (lt_trans zero_lt_one hZ)
  rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero _ h0)]
  exact h

end RationalFunctionValuationAtValue
end G
end PadicSections
