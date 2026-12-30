import Mathlib

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds
open Module Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def bound (g d : ℕ) : ℕ := (ack 6 (g + 9) * d) ^ ack 6 (g + 9)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Small {κ ι : Type} (X : ℕ) (S : Set (Matrix κ ι ℤ)) : Prop := S ⊆ AddSubgroup.closure {a ∈ S | ∀ i j, |a i j| ≤ X}

def disc {R : Type} [Ring R] {r : ℕ} (b : Basis (Fin r) ℤ R) : ℤ :=
  (of fun i j => LinearMap.trace ℤ R (LinearMap.mulLeft ℤ (b i * b j))).det

def Order (X : ℕ) (R : Subring (Matrix ι ι ℤ)) : Prop :=
  Small X (R : Set (Matrix ι ι ℤ)) ∧ ∃ (r : ℕ) (b : Basis (Fin r) ℤ R), disc b ≠ 0 ∧ |disc b| ≤ X

def hodge (j : Matrix ι ι ℝ) : LieSubalgebra ℚ (Matrix ι ι ℚ) :=
  sInf {𝔥 | j ∈ Submodule.span ℝ ((fun a : Matrix ι ι ℚ => a.map (Rat.cast : ℚ → ℝ)) '' 𝔥)}

def Riemann (j : Matrix ι ι ℝ) (E : Matrix ι ι ℤ) : Prop := Eᵀ = -E ∧ (jᵀ * E.map (Int.cast : ℤ → ℝ)).PosDef

def Datum (X : ℕ) (x : LieSubalgebra ℚ (Matrix ι ι ℚ) × Matrix ι ι ℤ) : Prop :=
  Small X {a | a.map (Int.cast : ℤ → ℚ) ∈ x.1} ∧ (∀ i j, |x.2 i j| ≤ X) ∧ x.2.det ≤ X

def IsBasis {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (P : Matrix (Fin g) ι ℂ) (j : Matrix ι ι ℝ) : Prop :=
  (Function.Bijective fun x : ι → ℝ => P *ᵥ fun i => (x i : ℂ)) ∧
    (∀ z, z ∈ Λ ↔ ∃ m : ι → ℤ, z = P *ᵥ fun i => (m i : ℂ)) ∧ P * j.map Complex.ofReal = Complex.I • P

end AbelianUniformBounds
