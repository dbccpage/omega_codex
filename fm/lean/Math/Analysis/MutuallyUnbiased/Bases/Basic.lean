import Mathlib.Analysis.InnerProductSpace.PiL2
import analysis.mutually_unbiased.matrix.Definitions
import analysis.mutually_unbiased.Model

namespace OAI

noncomputable section
open scoped BigOperators

namespace MUB6

/-- Maximum expressed as a supremum of attainable finite family sizes. -/
def N6 : ℕ := sSup {n : ℕ | Attainable n}

end MUB6

end

end OAI
