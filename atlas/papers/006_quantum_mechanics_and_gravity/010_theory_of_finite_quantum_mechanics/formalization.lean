/-!
# 010 Theory of Finite Quantum Mechanics — Lean Formalization

This file formalizes the core concepts of the theory of finite quantum
mechanics: the finite-dimensional Hilbert space as `Fin n → ℂ`, the
inner product, quantum states as normalized vectors, and key properties
of orthonormal bases.
-/

import Mathlib

namespace FiniteQuantumMechanics

variable {n : ℕ}

/-! ## Finite Hilbert Space -/

/-- A finite Hilbert space of dimension `n` is represented as functions
from `Fin n` to `ℂ`. -/
def finiteHilbert (n : ℕ) : Type := Fin n → ℂ

/-- A quantum state is a vector in the finite Hilbert space. -/
def quantumState (n : ℕ) : Type := finiteHilbert n

/-- The inner product of two vectors: `⟨ψ|φ⟩ = ∑ i, conj (ψ i) * φ i`. -/
def innerProduct {n : ℕ} (ψ φ : finiteHilbert n) : ℂ :=
  ∑ i, (Complex.conj (ψ i) * φ i)

/-- The norm squared of a vector. -/
def normSquared {n : ℕ} (ψ : finiteHilbert n) : ℝ :=
  (innerProduct ψ ψ).re

/-- A vector is normalized if its norm squared equals 1. -/
def isNormalized {n : ℕ} (ψ : finiteHilbert n) : Prop :=
  normSquared ψ = 1

/-! ## Basis states -/

/-- The `k`-th basis vector in `Fin n → ℂ`. -/
def basisState (n : ℕ) (k : Fin n) : finiteHilbert n :=
  fun i => if i = k then 1 else 0

/-- Basis states are normalized. -/
theorem basis_normalized (n : ℕ) (k : Fin n) :
    isNormalized (basisState n k) := by
  simp [isNormalized, normSquared, innerProduct, basisState]
  simp [Finset.sum_ite_eq']
  norm_num

/-- Distinct basis states are orthogonal. -/
theorem basis_orthogonality (n : ℕ) (j k : Fin n) (h : j ≠ k) :
    innerProduct (basisState n j) (basisState n k) = 0 := by
  simp [innerProduct, basisState]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hij : i = j
  · by_cases hik : i = k
    · exact absurd (hij.trans hik.symm) h
    · simp [hik]
  · simp [hij]

end FiniteQuantumMechanics
