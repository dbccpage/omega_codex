module

public import Gln.ForMathlib.Analysis.WeylIntegration.DiagonalTorus.Defs

@[expose] public section

open Matrix

namespace Science.WeylIntegration

variable {n : ℕ}

theorem diagU_mul (z w : Fin n → Circle) : diagU (z * w) = diagU z * diagU w := by
  apply Subtype.ext
  change diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal]
  rfl

end Science.WeylIntegration
