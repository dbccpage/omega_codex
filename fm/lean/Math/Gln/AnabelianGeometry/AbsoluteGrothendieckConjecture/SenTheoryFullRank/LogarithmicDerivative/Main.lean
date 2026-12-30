import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.LogarithmicDerivative.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.LogarithmicDerivative.Eigenvalue.Main

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative

theorem approx_logDeriv_eigenvalue : approxLogDerivEigenvalue := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW L Y C0 hC0 M n hn Q1 hQ1 Q2 hQ2 h1 h2 y ε hyp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + M := ⟨n - M, by omega⟩
  exact EigenvalueCharacters.approx_logDeriv_eigenvalue_estimate hW Y C0 hC0 m M (by omega) hQ1 hQ2 h1 h2 y ε hyp

end AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative
