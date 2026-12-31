import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.HyperbolicCurve

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂
def HasBoundedLocalDegreesAtPlace (p l : ℕ) [Fact p.Prime] (L : Type) [Field L] : Prop := ∃ (i : L →+* PadicAlgCl p) (N : ℕ), ∀ a, ¬ l ^ N ∣ (minpoly ℚ_[p] (i a)).natDegree
def IsomorphismsOverBoundedDegreeTowers : Prop := ∀ (p l n : ℕ) [Fact p.Prime] (X Y : HyperbolicCurve) (α : X.P ≃ₜ* Y.P), p ≠ 2 → l.Prime → l ≠ 2 → l ≠ p → IsGaloisOrFiniteTower ℚ n X.L → IsGaloisOrFiniteTower ℚ n Y.L → ¬ IsAlgClosed Y.L → HasBoundedLocalDegreesAtPlace p l X.L →
  ∃! θ : X.T ≃+* Y.T, ∀ g x, θ (g x) = α g (θ x)
def NumberFieldTowerExamples : Prop := ∀ (p l : ℕ) [Fact p.Prime] (L : Type) [Field L] [CharZero L], l.Prime → (IsGaloisOrFiniteTower ℚ 0 L → HasBoundedLocalDegreesAtPlace p l L) ∧
  (∀ q : ℕ, q.Prime → q ≠ l → IsCyclotomicExtension (Set.range (q ^ ·)) ℚ L → IsGaloisOrFiniteTower ℚ 1 L ∧ ¬ IsGaloisOrFiniteTower ℚ 0 L ∧ HasBoundedLocalDegreesAtPlace p l L) ∧ ∀ n, IsGaloisOrFiniteTower ℚ n L → ∃ X Y : HyperbolicCurve, Nonempty (L ≃+* X.L) ∧ X.C = ∅ ∧ Nonempty (L ≃+* Y.L) ∧ Y.IsAffineCurve
end ProPGrothendieck.CurvesOverTowers
