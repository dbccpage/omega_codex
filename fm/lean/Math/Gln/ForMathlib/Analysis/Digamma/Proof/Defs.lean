import Gln.ForMathlib.Complements

namespace Science.Digamma

noncomputable def majorant (δ u : ℝ) : ℝ := √u * (1 + u⁻¹) * Real.exp (-δ * u)

end Science.Digamma
