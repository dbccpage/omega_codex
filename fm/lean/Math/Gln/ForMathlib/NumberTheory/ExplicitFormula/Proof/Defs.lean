import Gln.ForMathlib.Complements
import Gln.ForMathlib.NumberTheory.ExplicitFormula.Xi.Defs

namespace Science.ExplicitFormula

noncomputable def transform (G : ℝ → ℂ) (s : ℂ) : ℂ := mellin (G ∘ Real.log) (s - 1 / 2)

def SmallRight (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → ‖f s‖ ≤ Real.exp (C * (1 + ‖s‖) ^ (5 / 4 : ℝ))

end Science.ExplicitFormula
