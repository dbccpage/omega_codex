import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.NormalizedDeterminant
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements

namespace AbsoluteGrothendieck.DeterminantFactorization.De
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top MvPowerSeries
  Filter Topology

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

section
variable {d : ℕ} (w : ℤ) {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d)}

theorem c_ev_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) (ξ : Fin d → ℂ_[p]) (n : ℕ) (hξ : ∀ i, ξ i ^ p ^ n = 1)
    (σ : padicInertiaSubgroup p) :
    ev p ξ (normalizedDet w U σ) = padicIntToComplexPadic p ((inertiaCyclotomicChar p σ ^ (-w) : ℤ_[p]ˣ) : ℤ_[p]) *
      (Matrix.of fun i j => ev p ξ (U σ i j)).det := by
  obtain ⟨E, hE1, hE2, -⟩ := ((hEV d).2.2 n ξ hξ).1
  rw [normalizedDet, ← hE1, map_mul, hE2, RingHom.map_det]
  congr 2
  ext i j
  simp [hE1]

end

end

end AbsoluteGrothendieck.DeterminantFactorization.De
