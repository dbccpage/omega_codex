import Gln.AbelianVarieties.ThetaFunctions.ThetaSeries.Defs

namespace AnalyticThetaSeries.K

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem ex_natCast_mul (t : ℂ) (n : ℕ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← exp_nat_mul, mul_left_comm]

end AnalyticThetaSeries.K
