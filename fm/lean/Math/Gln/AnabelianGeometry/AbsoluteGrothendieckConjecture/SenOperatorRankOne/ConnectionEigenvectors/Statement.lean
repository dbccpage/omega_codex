import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.VanishingClauses

namespace AbsoluteGrothendieck.SenOperatorRankOne.ConnectionEigenvectors

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt

def levelIdealMemDescends : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L)
    (n n' : ℕ) (g : MvPowerSeries (Fin S.g) Cp),
      L.n0 ≤ n → L.n0 ≤ n' → Y.rho n ≤ Y.rk n' → g ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n') →
      Y.jt n' g ∈ transverseVariableIdeal S n' → Y.jt n g ∈ transverseVariableIdeal S n

def levelFormImpliesCorollary : Prop := leafEigenfunctionExponentAtLevel → leafEigensectionClassCorollary

end AbsoluteGrothendieck.SenOperatorRankOne.ConnectionEigenvectors
