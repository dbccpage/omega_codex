import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

open NormedSpace

namespace Science.CompactGroups

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

open scoped Matrix.Norms.Operator in
theorem continuous_exp_matrix : Continuous (exp : Matrix n n 𝕜 → Matrix n n 𝕜) := by exact exp_continuous

end Science.CompactGroups
