import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafBundle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

def leafBundleSplittingTheorem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (_ : W4Norm S) (_ : S.sDom) (_ : S.taAreMonomialVariables) (L : LeafData S)
    (Y : leafFunctionData S L), openSubgroupLatticeActionStatement S → ∀ N : leafBundle S L Y, leafBundleDecomposes N

end AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt
