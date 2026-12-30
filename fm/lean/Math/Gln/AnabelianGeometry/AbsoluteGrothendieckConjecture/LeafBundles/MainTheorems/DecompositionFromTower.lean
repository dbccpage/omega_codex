import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.MainTheorems.Invariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.MainTheorems.Splitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.WithDirectImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.Conclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Main

namespace AbsoluteGrothendieck.LeafBundles.Top

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

theorem leafBundleSplittingTheorem_of_towerOfSplitting (hS : AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split.classSplittingTheorem)
    (hTow : ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
      [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
      (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MulSemiringAction G Cp] (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L)
      (N : leafBundle S L Y), AbsoluteGrothendieck.LeafBundles.ClassDecomposition.towerOfSplitting N) :
    leafBundleSplittingTheorem :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.leaf_decomposition_of_injective_part fun p _ Cp _ _ _ _ _ G _ _ _ _ S hN _ hT L Y hTT N =>
    ⟨AbsoluteGrothendieck.LeafBundles.ClassDecomposition.TwoInj_thm N,
      AbsoluteGrothendieck.LeafBundles.ClassDecomposition.decomposition_of_tower N hS invariance_theorem hN hT hTT (hTow p Cp G S L Y N)
        (AbsoluteGrothendieck.LeafBundles.ClassDecomposition.horizontalGeneration_holds N)⟩

end AbsoluteGrothendieck.LeafBundles.Top
