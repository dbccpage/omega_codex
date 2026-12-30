import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.ExponentialDensity

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def variablesExpApproximable (S : W4Base p Cp G) (C1 : Subfield Cp) : Prop :=
  isExpCombinationLimit S C1 (MvPowerSeries.X 0) ∧
    (∀ j : Fin S.d, isExpCombinationLimit S C1 (MvPowerSeries.C (S.ta j.succ) * MvPowerSeries.X 0)) ∧
    ∀ l : Fin S.e, isExpCombinationLimit S C1 (MvPowerSeries.X l.succ)

theorem Lift_gens (S : W4Base p Cp G) (hfin : componentBoundFiniteExtension S)
    (hgens : W4Norm S → S.taAreMonomialVariables → variablesExpApproximable S (closedGaussVariableField S)) : componentBoundLiftToTate S :=
  Lift_final2 S hfin fun hW hmono =>
    den1_of_gens S _ (hgens hW hmono).1 (hgens hW hmono).2.1 (hgens hW hmono).2.2

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
