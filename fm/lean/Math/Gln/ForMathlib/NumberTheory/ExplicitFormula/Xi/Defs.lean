import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace Science.ExplicitFormula

noncomputable def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

end Science.ExplicitFormula
