import Gln.ForMathlib.Complements

open Matrix

namespace Science.FlagVarieties

variable {n : Type} [Fintype n] [LinearOrder n] {R : Type*} [CommRing R]

def leadMinor (M : Matrix n n R) (i : n) : R := (M.toSquareBlockProp (· ≤ i)).det

structure IsUnitriangular (v : Matrix n n R) : Prop where
  upper : v.IsUpperTriangular
  diag : ∀ i, v i i = 1

end Science.FlagVarieties
