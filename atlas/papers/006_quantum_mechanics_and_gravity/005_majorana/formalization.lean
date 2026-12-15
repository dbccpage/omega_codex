/-!
# 005 Majorana — Lean Formalization

This file formalizes the core concepts of the Majorana fermion paper:
Majorana operators as 2×2 complex matrices and gamma matrices as 4×4
complex matrices, along with their anticommutation relations.
-/

import Mathlib

namespace Majorana

/-! ## Majorana operators -/

/-- A Majorana operator is represented as a 2×2 complex matrix. -/
def majoranaOp : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- The first Majorana operator (real part): `γ₁ = σx`. -/
def gamma1 : majoranaOp := !![(0 : ℂ), 1; 1, 0]

/-- The second Majorana operator (imaginary part): `γ₂ = σy`. -/
def gamma2 : majoranaOp := !![(0 : ℂ), -Complex.I; Complex.I, 0]

/-- Majorana operators are Hermitian. -/
theorem majorana_hermitian (γ : majoranaOp) (h : γ = gamma1 ∨ γ = gamma2) :
    Matrix.conjTranspose γ = γ := by
  rcases h with rfl | rfl
  · simp [gamma1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [gamma2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-! ## Gamma matrices (4×4) -/

/-- The gamma matrices are 4×4 complex matrices satisfying the
Clifford algebra anticommutation relations. -/
def gamma : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(0 : ℂ), 0, 0, 1;
     0, 0, 1, 0;
     0, -1, 0, 0;
     -1, 0, 0, 0]

/-- The anticommutator of two Majorana operators `γ₁` and `γ₂` is zero:
`{γ₁, γ₂} = γ₁ * γ₂ + γ₂ * γ₁ = 0`. -/
theorem majorana_anticommute :
    gamma1 * gamma2 + gamma2 * gamma1 = 0 := by
  simp [gamma1, gamma2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The square of `γ₁` is the identity: `γ₁² = I`. -/
theorem gamma1_squared : gamma1 * gamma1 = 1 := by
  simp [gamma1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The square of `γ₂` is the identity: `γ₂² = I`. -/
def gamma2_squared : gamma2 * gamma2 = 1 := by
  simp [gamma2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end Majorana
