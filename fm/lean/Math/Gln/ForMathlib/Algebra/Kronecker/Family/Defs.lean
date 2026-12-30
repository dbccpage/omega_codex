module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

@[expose] public section

open Matrix

namespace Science.QuantumEntropy

def piKronecker {ι R : Type*} {m n : ι → Type*} [Fintype ι] [CommMonoid R] (A : ∀ i, Matrix (m i) (n i) R) :
    Matrix (∀ i, m i) (∀ i, n i) R :=
  of fun x y => ∏ i, A i (x i) (y i)

end Science.QuantumEntropy
