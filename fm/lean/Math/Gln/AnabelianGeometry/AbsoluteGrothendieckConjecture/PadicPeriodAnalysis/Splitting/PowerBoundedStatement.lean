import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplittingStatement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open Classical in
def PowerBoundedRenormingStep : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (E : Type) [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    (U V : E →L[K] E) (P : Polynomial K) (c : K),
    U * V = V * U → (∃ C : ℝ, ∀ (j k : ℕ) (w : E), ‖(U ^ k) ((V ^ j) w)‖ ≤ C * ‖w‖) →
    P.Monic → (∀ i, ‖P.coeff i‖ ≤ 1) → ‖c‖ < 1 → Polynomial.aeval U P = c • V →
    ∀ R : Finset K, AbsoluteGrothendieck.isRootClusterRepresentatives P (AbsoluteGrothendieck.normRootRadius c P.natDegree) R →
      DirectSum.IsInternal (fun b : R => AbsoluteGrothendieck.limsupGrowthLeSubspace U (b : K) (AbsoluteGrothendieck.normRootRadius c P.natDegree)) ∧
        ∀ b ∈ R, IsClosed (AbsoluteGrothendieck.limsupGrowthLeSubspace U b (AbsoluteGrothendieck.normRootRadius c P.natDegree) : Set E)

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
