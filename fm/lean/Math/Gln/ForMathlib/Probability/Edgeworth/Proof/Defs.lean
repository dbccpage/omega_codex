import Gln.ForMathlib.Calculus.Fourier.Defs
import Gln.ForMathlib.Probability.Edgeworth.Defs

open ProbabilityTheory

namespace Science.Edgeworth

noncomputable def expansionCharFun (a κ t : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) ^ 2 / 2) * (1 + a * (Complex.I * t) + κ * (Complex.I * t) ^ 3 / 6)

noncomputable def expansionDensity (a κ x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x * (1 + a * x + κ * (x ^ 3 - 3 * x) / 6)

noncomputable def periodicTailWeight (B u : ℝ) : ℝ :=
  |Real.sin (Real.pi * u)| * Real.exp (-2 * B ^ 2 * Real.sin (Real.pi * u) ^ 2) / (1 + u ^ 2)

noncomputable def sineRemainderKernel (u : ℝ) : ℝ := (u - Real.sin u) / u ^ 3

noncomputable def fejerKernel (u : ℝ) : ℝ := Real.sinc (u / 2) ^ 2

noncomputable def intervalFourier (α β : ℝ) : ℝ → ℂ :=
  Fourier.transform ((Set.Ioc α β).indicator 1 - (Set.Ioc β α).indicator 1)

end Science.Edgeworth
