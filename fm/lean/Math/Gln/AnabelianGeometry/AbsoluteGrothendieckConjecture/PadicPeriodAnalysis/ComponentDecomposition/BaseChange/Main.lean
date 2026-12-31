import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.PolynomialApproximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.Truncation

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def componentBoundLiePolyOfGroupRing (S : W4Base p Cp G) : Prop :=
  W4Norm S → S.taAreMonomialVariables → KummerSupNormMultiplicative S → SubfieldGroupRingComponentBound S →
    ∃ K : ℝ, 0 ≤ K ∧ componentBoundLiePoly S (closedGaussVariableField S) K

theorem Lift_thm (S : W4Base p Cp G) (hfin : componentBoundFiniteExtension S)
    (hpoly : componentBoundLiePolyOfGroupRing S) : componentBoundLiftToTate S := by
  refine Lift_of'' S hfin (componentBoundBaseField''_of S fun hW hmono apply_eq_root_pow_mul hDC => ?_)
  exact ⟨closedGaussVariableField S, approxByLieCoordPoly_thm S hmono, hpoly hW hmono apply_eq_root_pow_mul hDC⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
