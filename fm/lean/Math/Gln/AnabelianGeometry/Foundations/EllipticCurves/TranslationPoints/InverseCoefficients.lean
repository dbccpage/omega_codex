import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

def InverseCoefficientBound : Prop := ∀ (r : ℕ) (S K : Type) [NormedField S] [NormedCommRing K] (L : Lr r S K) (w v : K)
    (N : Fin (r + 1) → ℤ) (ρ : ℝ), 0 ≤ ρ → (∀ j, ‖L.co w j (N j)‖ = 1) → (∀ j i, ‖L.co w j i‖ ≤ 1) →
  (∀ j i, i < N j → ‖L.co w j i‖ ≤ ρ) → w * v = 1 → ‖v‖ ≤ 1 → ∀ j i, i < -N j → ‖L.co v j i‖ ≤ ρ

def ProductCoefficientBound : Prop := ∀ (r : ℕ) (S K : Type) [NormedField S] [NormedCommRing K] (L : Lr r S K) (a b : K)
    (A B : Fin (r + 1) → ℤ) (ρ : ℝ), 0 ≤ ρ → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → (∀ j i, i < A j → ‖L.co a j i‖ ≤ ρ) →
  (∀ j i, i < B j → ‖L.co b j i‖ ≤ ρ) → ∀ j i, i < A j + B j → ‖L.co (a * b) j i‖ ≤ ρ

end PadicSections.G.LocalCurveModels
