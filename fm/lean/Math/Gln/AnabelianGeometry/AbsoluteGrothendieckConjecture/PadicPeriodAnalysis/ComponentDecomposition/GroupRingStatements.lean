import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormStatements

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

open Classical in
def expSumComponentAt (S : W4Base p Cp G) (s : Finset (padicRationalSpace p S.h)) (a : padicRationalSpace p S.h → Cp)
    (b : padicRationalSpace p S.h) : S.PS :=
  ∑ v ∈ s with v - b ∈ AddSubgroup.closure S.T,
    MvPowerSeries.C (a v) * S.expLin (S.lin (v - b))

def SubfieldGroupRingComponentBound (S : W4Base p Cp G) : Prop :=
  W4Norm S → S.taAreMonomialVariables → ∃ K : ℝ, ∀ C1 : Subfield Cp, IsClosed (C1 : Set Cp) → S.C ≤ C1 →
    C1 ≤ S.F' → TaMonomialOverSubfield S C1 → ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
    ∀ (s : Finset (padicRationalSpace p S.h)) (a : padicRationalSpace p S.h → Cp),
      (∀ v ∈ s, v ∈ S.lat n) → (∀ v ∈ s, a v ∈ C1) →
      ∀ b ∈ s, S.gauss (expSumComponentAt S s a b) ≤
        K * S.snorm (∑ v ∈ s, S.mono v (MvPowerSeries.C (a v)))

def componentBoundLiftToTate (S : W4Base p Cp G) : Prop :=
  KummerSupNormMultiplicative S → SubfieldGroupRingComponentBound S → gaussFieldComponentBound S

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
