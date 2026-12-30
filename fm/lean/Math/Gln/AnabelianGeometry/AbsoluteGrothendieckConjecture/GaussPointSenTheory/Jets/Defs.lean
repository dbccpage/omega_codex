import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Truncations

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def jetCoeffsAt {h R : ℕ} (z : Fin h → ℂ_[p]) (k : ℕ) (v : Fin R → padicComplexPowerSeries p h) :
    Fin R × multiIndexDegLe h k → ℂ_[p] :=
  fun rK => taylorCoeffAt z (v rK.1) rK.2.1

def shiftedMonomial {h : ℕ} (z : Fin h → ℂ_[p]) (K : Fin h →₀ ℕ) : padicComplexPowerSeries p h :=
  ∏ i, (X i - C (z i)) ^ (K i)

def jetPolynomial {h R k : ℕ} (z : Fin h → ℂ_[p]) (y : Fin R × multiIndexDegLe h k → ℂ_[p]) :
    Fin R → padicComplexPowerSeries p h :=
  fun r => ∑ K : multiIndexDegLe h k, C (y (r, K)) * shiftedMonomial z K.1

def jetOperator {d e R : ℕ} (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (th : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (z : Fin (d + 1 + e) → ℂ_[p]) (k : ℕ)
    (T0 : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e)))
    (y : Fin R × multiIndexDegLe (d + 1 + e) k → ℂ_[p]) : Fin R × multiIndexDegLe (d + 1 + e) k → ℂ_[p] :=
  jetCoeffsAt z k (fun r => senDerivation₂ p d e c th (jetPolynomial z y r) + (T0.mulVec (jetPolynomial z y)) r)

end

end AbsoluteGrothendieck.GaussPointSenTheory.J
