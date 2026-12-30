import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open Finset

noncomputable section

def classProjectorBoundModule : Prop :=
  ∀ (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
    (V : Type) [AddCommGroup V] [Module C V] (N : V → ℝ),
    (∀ x, 0 ≤ N x) → (∀ x y, N (x + y) ≤ max (N x) (N y)) → (∀ (c : C) x, N (c • x) ≤ ‖c‖ * N x) →
    (∀ S : Finset C, ∃ x : C, ‖x‖ ≤ 1 ∧ ∀ s ∈ S, ‖s‖ ≤ 1 → 1 ≤ ‖x - s‖) →
    ∀ (p : ℕ), p.Prime → ‖(p : C)‖ = (p : ℝ)⁻¹ →
    ∀ (k g : ℕ) (c : C), c ≠ 0 → ‖c‖ < 1 → (p : ℝ)⁻¹ ≤ ‖c‖ ^ (p ^ k) →
    ∀ (S : Finset (Fin g → ℤ)) (φ : (Fin g → ℤ) → V) (M : ℝ),
      (∀ Y : Fin g → C, (∀ i, ‖Y i - 1‖ ≤ ‖c‖) → N (∑ m ∈ S, (∏ i, Y i ^ m i) • φ m) ≤ M) →
      ∀ a : Fin g → ℤ,
        N (∑ m ∈ S with ∀ i, ((p ^ k : ℕ) : ℤ) ∣ m i - a i, φ m) ≤ (p : ℝ) ^ g * M

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
