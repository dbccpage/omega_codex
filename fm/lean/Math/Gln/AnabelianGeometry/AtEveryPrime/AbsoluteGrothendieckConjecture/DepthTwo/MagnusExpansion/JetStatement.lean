import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def jetOfDerivIsDerivAtEveryPrime : Prop :=
  ∀ (hp2 : 2 ≤ p) {h : ℕ} (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p h)) (n : ℕ)
    (Th : Fin h × (Fin h →₀ ℕ) → Fin h × (Fin h →₀ ℕ) → ℂ_[p]),
    isSemilinearModuleData p H a U → isNullColMatrix Th → isSenDerivMatrix p H (rescaledActionMatrixAtEveryPrime p hp2 a U n) Th →
      isSenDerivMatrix p H (repMatrixComplexPadic p (foxJetMatrix p a U)) (foxJetOfDeriv p (sharpRootEpsilonSubOneAtEveryPrime p hp2 n) Th)

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
