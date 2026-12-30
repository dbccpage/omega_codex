module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def riemannMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

def thetaProduct (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin 4 → Fin g → ℝ)
    (z : Fin 4 → Fin g → ℂ) : ℂ :=
  ∏ i, thetaMoment (S i) τ (a i) (z i)

def riemannShift (a : Fin 4 → Fin g → ℝ) (α : Fin g → Fin 2) : Fin 4 → Fin g → ℝ :=
  fun i j => ∑ k, riemannMatrix i k * a k j + ((α j : ℕ) : ℝ) / 2

def riemannArgument (z : Fin 4 → Fin g → ℂ) (β : Fin g → Fin 2) : Fin 4 → Fin g → ℂ :=
  fun i j => ∑ k, (riemannMatrix i k : ℂ) * z k j + ((β j : ℕ) : ℂ) / 2

def riemannCoefficient (a : Fin 4 → Fin g → ℝ) (β : Fin g → Fin 2) : ℂ :=
  ((2 : ℂ) ^ g)⁻¹ * exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * a 0 j))

end AbcNumberFields.ThetaHeights
