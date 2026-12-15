/-!
# 007 Quantum Computing — Lean Formalization

This file formalizes the core definitions and theorems of the quantum
computing paper: the qubit as a pair of complex amplitudes, the standard
quantum gates (Hadamard, Pauli-X, Pauli-Y, Pauli-Z), and the Born rule.
-/

import Mathlib

namespace QuantumComputing

/-! ## Qubit definition -/

/-- A qubit is represented as a pair of complex amplitudes `(α, β)`
representing the state `α|0⟩ + β|1⟩`. -/
structure Qubit where
  /-- Amplitude for the `|0⟩` basis state. -/
  α : ℂ
  /-- Amplitude for the `|1⟩` basis state. -/
  β : ℂ

deriving Repr

/-- The computational basis state `|0⟩ = (1, 0)`. -/
def ket0 : Qubit := ⟨1, 0⟩

/-- The computational basis state `|1⟩ = (0, 1)`. -/
def ket1 : Qubit := ⟨0, 1⟩

/-- The equal superposition state `|+⟩ = (1/√2, 1/√2)`. -/
def ketPlus : Qubit := ⟨1/√2, 1/√2⟩

/-! ## Quantum gates as 2×2 complex matrices -/

/-- A quantum gate is a 2×2 complex matrix. -/
abbrev Gate := Matrix (Fin 2) (Fin 2) ℂ

/-- The Hadamard gate. -/
def H : Gate := !![(1/√2 : ℂ), 1/√2; 1/√2, -1/√2]

/-- The Pauli-X (NOT) gate. -/
def X : Gate := !![(0 : ℂ), 1; 1, 0]

/-- The Pauli-Y gate. -/
def Y : Gate := !![(0 : ℂ), -Complex.I; Complex.I, 0]

/-- The Pauli-Z gate. -/
def Z : Gate := !![(1 : ℂ), 0; 0, -1]

/-- The identity gate. -/
def I_gate : Gate := !![(1 : ℂ), 0; 0, 1]

/-! ## Applying gates to qubits -/

/-- Apply a gate to a qubit, yielding a new qubit. -/
def applyGate (g : Gate) (q : Qubit) : Qubit :=
  ⟨g 0 0 * q.α + g 0 1 * q.β, g 1 0 * q.α + g 1 1 * q.β⟩

/-! ## Key theorems -/

/-- The Hadamard gate applied to `|0⟩` yields the equal superposition `|+⟩`. -/
theorem hadamard_ket0 : applyGate H ket0 = ketPlus := by
  simp [H, ket0, ketPlus, applyGate]
  norm_num
  <;> ring_nf
  <;> simp [Real.sqrt_eq_iff_eq_sq]

/-- The Hadamard gate applied twice is the identity. -/
theorem H_squared : H * H = I_gate := by
  simp [H, I_gate]
  ext i j
  fin_cases i <;> fin_cases j <;>
    field_simp
  <;> ring_nf
  <;> simp [Real.sqrt_eq_iff_eq_sq]
  <;> norm_num
  <;> ring

/-- The Pauli-X gate applied twice is the identity. -/
theorem X_squared : X * X = I_gate := by
  simp [X, I_gate]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Born rule gives probabilities from squared amplitudes. -/
def bornProb (q : Qubit) (basis : Fin 2) : ℂ :=
  match basis with
  | 0 => q.α * q.α
  | 1 => q.β * q.β

end QuantumComputing
