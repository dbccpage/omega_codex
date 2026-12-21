/-
  HadamardGate.lean

  Track A zero-Mathlib reconstruction of the one integer gate of
  `007_quantum_computing` (paper.md, "Complexity plants and one query bound"),
  with the gate definitions of the vendored external library
  `fm/lean/External/LeanQuantum-main` (inQWIRE/LeanQuantum, MIT) as the
  blueprint: `Quantumlib/Data/Gate/Basic.lean` defines
  `hadamard : CSquare 2 := sqrt 2 ⁻¹ • !![1, 1; 1, -1]` over Mathlib, and
  `Quantumlib/Computation.lean` proves the Pauli action lemmas with
  `solve_matrix`.

  Scope differences, per the Omega Codex intake policy
  (atlas/documentation/external_lean_sources.md, Track A):
  this module reconstructs the unnormalized integer matrix
  `K = [[1, 1], [1, -1]]` and its identities in Init-only Lean 4.35.0 with
  no Mathlib, no `sorry`, no `Classical.choice`, and no `native_decide`.
  The `sqrt 2 ⁻¹` normalization of the blueprint is not reconstructed; the
  Gram identity below records that the integer carrier is unnormalized.
  The Born weights are exact reduced numerator-denominator pairs on the two
  declared vectors.

  AuthorityEffect: None. Not the Gottesman-Knill theorem. Not a device
  certification.
-/

namespace HadamardGate

/-- A 2x2 integer matrix as a pair of rows. -/
abbrev Mat2 := (Int × Int) × (Int × Int)

/-- A 2x2 integer vector is a pair of entries. -/
abbrev Vec2 := Int × Int

def mul2 (A B : Mat2) : Mat2 :=
  ( (A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2)
  , (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2) )

def transpose2 (A : Mat2) : Mat2 := ((A.1.1, A.2.1), (A.1.2, A.2.2))

def scale2 (s : Int) (A : Mat2) : Mat2 :=
  ((s * A.1.1, s * A.1.2), (s * A.2.1, s * A.2.2))

def mulVec (A : Mat2) (v : Vec2) : Vec2 :=
  (A.1.1 * v.1 + A.1.2 * v.2, A.2.1 * v.1 + A.2.2 * v.2)

/-- The one integer gate of the paper: the blueprint `hadamard` without the
    `sqrt 2 ⁻¹` scalar. -/
def K : Mat2 := ((1, 1), (1, -1))

def pauliX : Mat2 := ((0, 1), (1, 0))

def pauliZ : Mat2 := ((1, 0), (0, -1))

def eye2 : Mat2 := ((1, 0), (0, 1))

/-- Raw squared-entry / total-square pairs. They represent probabilities
    only on nonzero vectors; they are not generally reduced fractions.
    The zero vector has denominator zero and is outside the Born domain. -/
def bornWeightPair (v : Vec2) : (Int × Int) × (Int × Int) :=
  ((v.1 * v.1, v.1 * v.1 + v.2 * v.2), (v.2 * v.2, v.1 * v.1 + v.2 * v.2))

theorem K_applied_to_zero_basis : mulVec K (1, 0) = (1, 1) := by
  decide

theorem K_gram_is_two_identity : mul2 (transpose2 K) K = scale2 2 eye2 := by
  decide

theorem K_times_X_times_K_is_two_Z : mul2 (mul2 K pauliX) K = scale2 2 pauliZ := by
  decide

theorem K_gram_is_not_the_identity : mul2 (transpose2 K) K ≠ eye2 := by
  decide

theorem born_weights_of_the_image : bornWeightPair (1, 1) = ((1, 2), (1, 2)) := by
  decide

theorem born_weights_of_the_zero_state : bornWeightPair (1, 0) = ((1, 1), (0, 1)) := by
  decide

theorem image_weights_differ_from_zero_state :
    bornWeightPair (1, 1) ≠ bornWeightPair (1, 0) := by
  decide

end HadamardGate
