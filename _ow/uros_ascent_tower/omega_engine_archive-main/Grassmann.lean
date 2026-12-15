import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Basic

open Matrix

/--
**Theorem: Grassmann Determinant (Fermionic Sign Problem)**

For a purely fermionic system, integrating out Grassmann variables
yields the determinant of the interaction matrix. This is the origin
of the sign problem since determinants can be negative.
-/
def grassmann_determinant
    {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R]
    (M : Matrix n n R)
    (grassmann_integral : Matrix n n R → R) : Prop :=
  grassmann_integral M = M.det
