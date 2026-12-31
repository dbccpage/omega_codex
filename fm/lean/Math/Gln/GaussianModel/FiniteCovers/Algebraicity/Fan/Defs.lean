import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.BoxesModTwoPower
import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.Existence.RootsStatement
open scoped FiniteCoverTheory.Flags

namespace FiniteCoverTheory.DivisibilityMarkings.Fan
open Shtuka₂ FiniteCoverTheory.Flags Real Av
noncomputable section

variable {G : Type} (W : Marked G)

def marking (n t k : ℕ) (L Δ : ℝ) (v : ℕ × G) : W.Flag (ZMod (2 ^ n)) :=
  if v.1 ∈ window L then ((Δ : ℝ) • turn W.toSystem (oddUnit n v.1 ^ k) (box W.toSystem n t)) else 0

def fan (n t k : ℕ) (L Δ : ℝ) : W.Flag (ZMod (2 ^ n)) := (((Δ * (window L).card)⁻¹ : ℝ) • av (marking W n t k L Δ))

structure IsFan (n t k : ℕ) (L Δ : ℝ) : Prop where
  size : t * log 2 - ‖fan W n t k L Δ‖ ^ 2 ≤ k * log n ^ 3
  nearlyContainsAverage (t' : ℕ) (L' : ℝ) : L + 5 * log n ≤ L' → L' ≤ n → t' * log 2 + k * L' ≤ t * log 2 + k * (L + 1) →
    shearDisplacement W.toSystem (fan W n t' k L' Δ) (fan W n t k L Δ) ^ 2 ≤ k * log n ^ 5

def HasFans : Prop :=
  ∀ᶠ n : ℕ in .atTop, ∀ (t k : ℕ) (L Δ : ℝ), t ≤ n → 1 ≤ k → log n ^ 3 ≤ L → L ≤ n → 0 < Δ → IsFan W n t k L Δ

end
end FiniteCoverTheory.DivisibilityMarkings.Fan
