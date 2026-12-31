import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.SingleRepresentationInvariance.Main

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

def leafTheoremOfLatticeTate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (_ : W4Norm S) (_ : S.sDom) (_ : S.taAreMonomialVariables) (L : LeafData S)
    (Y : leafFunctionData S L), AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition S → ∀ N : leafBundle S L Y, leafBundleDecomposes N

theorem top_LB : leafTheoremOfLatticeTate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hW hD hT L _ hTB N =>
    leafBundleDecomposes_of_almostInvariantApproximation N hW hD (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.almostInvariantApproximation_of_lattice_case hW hT L hTB)

theorem leafTheoremOfLatticeTate_imp (h : leafTheoremOfLatticeTate) : leafBundleSplittingTheorem :=
  fun p _ Cp _ _ _ _ _ G _ _ _ _ S hW hD hT L Y hTT N =>
    h p Cp G S hW hD hT L Y (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition_of_tateCondition S hTT) N

theorem leaf_theorem_via_latticeTate : leafBundleSplittingTheorem := leafTheoremOfLatticeTate_imp top_LB

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem
