import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.SecondOperator.Basic

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P
def IsRootProjectorFamily {k J : Type} [Field k] [Fintype J] (α β : k) {r : ℕ} (μ : Fin r → k) (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (Φ : ℕ → Submodule (PolynomialPowerSeries k⟦X⟧) (Fin r → PolynomialPowerSeries k⟦X⟧)) (L : J → k⟦X⟧) (ε : J → Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) : Prop :=
  ∑ j, ε j = 1 ∧ ∀ j B', B' = B - (C (.C (L j)) : PolynomialPowerSeries k⟦X⟧) • 1 → (∀ i ≠ j, ε i * ε j = 0) ∧ ε j * B = B * ε j + (ε j).map aw ∧ (∃ N, B'.map constantCoeff ^ N * (ε j).map constantCoeff = 0) ∧
    ∀ n S, S = (Φ n).map (ε j).mulVecLin → S ≤ Φ n ∧ (n ≠ 1 → ∀ c, L j = C c * X → HasFiniteRankStableSet α β μ B' S)
def ExistsTriangularBasis : Prop := P.ForallAlgClosedWeights fun k _ κ _ r => ∀ (μ : Fin r → k) B N Φ (J : Type) [Fintype J] (L : J → k⟦X⟧) ε x, IsErrorLoweredFlag κ (2 * κ) μ B 0 (N + 1) 0 Φ → (∀ n, ∃ S, IsCompl (Φ n) S) → Function.Injective L → IsRootProjectorFamily κ (2 * κ) μ B Φ L ε → Φ 1 = .span _ {x} → x ≠ 0 →
  (∀ a, D0 κ (2 * κ) (x a) + μ a • x a = 0) → de κ (2 * κ) μ B 0 x = 0 → ∃ (ν g B' : _) (a : Fin r), IsUnit g ∧ IntertwinesOperatorPairs κ (2 * κ) μ ν B B' g ∧ IsTriangularOneRootBlocks κ ν B' ∧ a.val = 0 ∧ ∀ b, g b a = x b
def MM : Prop := P.ForallWeightPlanes fun p _ _ _ _ _ θ d α β U x a => ∀ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 → ∀ r (b : Fin r → _) μ B, Ba θ d α β (PlaneCharacter x a t) b μ B → ∀ e j, tj θ e j t = ∑ i, (-μ i) ^ j
end ProPGrothendieck.SO.A.U
