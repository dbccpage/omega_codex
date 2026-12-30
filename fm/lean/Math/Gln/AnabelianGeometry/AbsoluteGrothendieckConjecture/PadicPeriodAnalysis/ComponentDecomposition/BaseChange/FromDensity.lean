import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.TwoStepReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.DensityReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.ClassComponents

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem Lift_final2 (S : W4Base p Cp G) (hfin : componentBoundFiniteExtension S)
    (hden : W4Norm S → S.taAreMonomialVariables → expSumsGaussDense S (closedGaussVariableField S)) : componentBoundLiftToTate S :=
  Lift_final S hfin fun hW hmono => expDense_of S _ (hden hW hmono)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
