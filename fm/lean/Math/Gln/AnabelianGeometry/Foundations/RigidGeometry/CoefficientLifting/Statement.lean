import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section
variable {r : ℕ} {O S K S' K' : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormedCommRing S'] [NormedCommRing K'] {D : PolarGapData r O}
def IsCoeffLift (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') (s : S → S') (ρ : ℝ) (x : K) (x' : K') : Prop :=
  ∀ j i, ‖C'.co x' j i - s (C.co x j i)‖ ≤ ρ
def IsCompatibleApproximateHom (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') (s : S → S') (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ IsApproximateHom s ρ ∧ ∀ c, ‖c‖ ≤ 1 → ‖s (C.ι c) - C'.ι c‖ ≤ ρ
end
def ExistsCoeffLift : Prop := ∀ (r : ℕ) (O S K S' K' : Type) [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormedCommRing S'] [NormedCommRing K']
    (D : PolarGapData r O) (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') (s : S → S') (ρ : ℝ), IsCompatibleApproximateHom C C' s ρ →
  ∀ x : K, ‖x‖ ≤ 1 → ∃ x', IsCoeffLift C C' s ρ x x' ∧ (po (C.co x) = 0 → po (C'.co x') = 0)
def CoeffLiftMultiplicative : Prop := ∀ (r : ℕ) (O S K S' K' : Type) [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormedCommRing S'] [NormedCommRing K']
    (D : PolarGapData r O) (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') (s : S → S') (ρ : ℝ), IsCompatibleApproximateHom C C' s ρ →
  ∀ (x y : K) (x' y' w' : K'), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → IsCoeffLift C C' s ρ x x' → IsCoeffLift C C' s ρ y y' →
    IsCoeffLift C C' s ρ (x * y) w' → ‖w' - x' * y'‖ ≤ ρ
def CoeffLiftInSubring : Prop := ∀ (r : ℕ) (O S K S' K' : Type) [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] [NormedCommRing S'] [NormedCommRing K']
    (D : PolarGapData r O) (C : PolarGapLaurentChart D S K) (C' : PolarGapLaurentChart D S' K') (s : S → S') (ρ : ℝ), IsCompatibleApproximateHom C C' s ρ →
  ∀ x ∈ C.A, ‖x‖ ≤ 1 → ∃ x' ∈ C'.A, IsCoeffLift C C' s ρ x x'
end PadicSections.G.LocalCurveModels
