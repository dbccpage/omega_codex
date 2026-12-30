import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.WithDirectImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DecompositionTower.FromSplittingInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.HorizontalGeneration.Conclusion

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem towerOf_thm (N : leafBundle S L Y) : towerOfSplitting N :=
  fun hS hI hP hW hT hTT => tower_full N hS hI hP hW hT hTT

theorem decomposition_of_splitting_invariance (N : leafBundle S L Y) (hS : AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split.classSplittingTheorem)
    (hI : almostInvariantTheoremMonomial) (hW : W4Norm S) (hT : S.taAreMonomialVariables) (hTT : openSubgroupLatticeActionStatement S) : exponentDecompositionExists N :=
  decomposition_of_tower N hS hI hW hT hTT (towerOf_thm N) (horizontalGeneration_holds N)

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
