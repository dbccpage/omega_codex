import Gln.ForMathlib.Complements

open MeasureTheory ProbabilityTheory

namespace Science.Edgeworth

noncomputable def expansion (a κ x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x - (a + κ * (x ^ 2 - 1) / 6) * gaussianPDFReal 0 1 x

def Nonlattice (μ : Measure ℝ) : Prop :=
  ¬ ∃ a h : ℝ, 0 < h ∧ ∀ᵐ x ∂μ, ∃ k : ℤ, x = a + h * k

end Science.Edgeworth
