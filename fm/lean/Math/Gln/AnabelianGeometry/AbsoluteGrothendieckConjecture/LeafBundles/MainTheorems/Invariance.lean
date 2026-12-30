import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.Embeddings.TraceReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.TraceDecomposition.CoefficientAction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.OpenSubgroups

namespace AbsoluteGrothendieck.LeafBundles.Top

theorem componentBoundFiniteExtension_holds (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base p Cp G) : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.componentBoundFiniteExtension S :=
  AbsoluteGrothendieck.LeafBundles.TraceDecomposition.componentBoundFiniteExtension_of_embeddingActs S fun F0 F h1 h2 h3 h4 h5 h6 =>
    AbsoluteGrothendieck.LeafBundles.TraceDecomposition.embeddingActsOnSpectralNorm_of_le S F0 F h1 h2 h3 h4 h5 h6

theorem invariance_theorem : AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.almostInvariantTheoremMonomial :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.almostInvariantTheoremMonomial_of_fin fun p _ Cp _ _ _ _ _ G _ _ _ _ S => componentBoundFiniteExtension_holds p Cp G S

end AbsoluteGrothendieck.LeafBundles.Top
