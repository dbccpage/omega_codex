import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Gln.ForMathlib.Algebra.Kronecker.Defs

open Matrix

namespace Science.QuantumEntropy

variable {ι R : Type*} {k m n : ι → Type*} [Fintype ι] [CommSemiring R]

theorem piKronecker_mul [DecidableEq ι] [∀ i, Fintype (m i)] (A : ∀ i, Matrix (k i) (m i) R)
    (B : ∀ i, Matrix (m i) (n i) R) : piKronecker A * piKronecker B = piKronecker fun i => A i * B i := by
  ext x y
  simp only [piKronecker, mul_apply, of_apply, ← Finset.prod_mul_distrib, Finset.prod_univ_sum,
    Fintype.piFinset_univ]

theorem piKronecker_diagonal [∀ i, DecidableEq (m i)] (d : ∀ i, m i → R) :
    piKronecker (fun i => diagonal (d i)) = diagonal fun x => ∏ i, d i (x i) := by
  ext x y
  by_cases h : x = y
  · simp [piKronecker, h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ hi)

theorem piKronecker_one [∀ i, DecidableEq (m i)] : piKronecker (fun i => (1 : Matrix (m i) (m i) R)) = 1 := by
  simpa using piKronecker_diagonal (m := m) (R := R) fun _ _ => 1

theorem piKronecker_conjTranspose [StarRing R] (A : ∀ i, Matrix (m i) (n i) R) :
    (piKronecker A)ᴴ = piKronecker fun i => (A i)ᴴ := by
  ext x y; simp [piKronecker]

end Science.QuantumEntropy
