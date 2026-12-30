import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Science.SymmetricSpaces

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

noncomputable def cayley (Y : Matrix m m R) : Matrix m m R := (1 + Y) * (1 - Y)⁻¹

end Science.SymmetricSpaces
