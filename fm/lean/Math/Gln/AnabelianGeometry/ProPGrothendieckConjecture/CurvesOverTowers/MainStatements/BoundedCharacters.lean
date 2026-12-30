import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.HyperbolicCurve

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.Birational₂
def HasBoundedOrderPCharacters (p : ℕ) [Fact p.Prime] (L : Type) [Field L] : Prop := ∃ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (D : ℕ), Nonempty (L ≃+* E) ∧
  ∀ H : OpenSubgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), {φ : H →* Multiplicative (ZMod p) | Continuous φ ∧ ∀ σ : H, σ.1 ∈ E.fixingSubgroup → φ σ = 1}.encard ≤ D
def SmallTowerIsomorphismTheorem : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X Y : HyperbolicCurve) (α : X.P ≃ₜ* Y.P), p ≠ 2 → IsGaloisOrFiniteTower ℚ_[p] n X.L → IsGaloisOrFiniteTower ℚ_[p] n Y.L → HasBoundedOrderPCharacters p X.L → HasBoundedOrderPCharacters p Y.L →
  (∀ g, Y.FixesConstants₄ (α g) ↔ X.FixesConstants₄ g) ∨ ¬ IsGaloisOrFiniteTower ℚ_[p] 0 X.L ∧ ¬ IsGaloisOrFiniteTower ℚ_[p] 0 Y.L → ∃! θ : X.T ≃+* Y.T, ∀ g x, θ (g x) = α g (θ x)
def SmallTowerExamples : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (∃ (L : Type) (_ : Field L), IsGaloisOrFiniteTower ℚ_[p] 1 L ∧ HasBoundedOrderPCharacters p L ∧ ¬ HasTameConstantExtension p L) ∧ ∀ (L : Type) [Field L], (IsGaloisOrFiniteTower ℚ_[p] 0 L → HasBoundedOrderPCharacters p L) ∧
  (∀ [Algebra ℚ_[p] L] (S : Set ℕ), IsCyclotomicExtension S ℚ_[p] L → IsGaloisOrFiniteTower ℚ_[p] 1 L ∧ HasBoundedOrderPCharacters p L) ∧ ∀ n, IsGaloisOrFiniteTower ℚ_[p] n L → ∃ X : HyperbolicCurve, Nonempty (L ≃+* X.L) ∧ X.C = ∅
end ProPGrothendieck.CurvesOverTowers
