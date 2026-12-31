import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DecompositionTower.WithLinearity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DecompositionTower.LevelDecomposition

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem towerW_full (N : leafBundle S L Y) (hS : classSplittingTheorem) (hI : almostInvariantTheoremMonomial)
    (hP : directImagesExist N) (hW : W4Norm S) (hT : S.taAreMonomialVariables) (hTT : openSubgroupLatticeActionStatement S) : hasWeakLevelTower N :=
  hasWeakLevelTower_of_linearLevelIsDecomposition N hS hI hP hW hT hTT (linearLevelIsDecomposition_thm N)

theorem tower_full (N : leafBundle S L Y) (hS : classSplittingTheorem) (hI : almostInvariantTheoremMonomial)
    (hP : directImagesExist N) (hW : W4Norm S) (hT : S.taAreMonomialVariables) (hTT : openSubgroupLatticeActionStatement S) : hasLevelTower N :=
  hasLevelTower_of_linearLevelIsDecomposition N hS hI hP hW hT hTT (linearLevelIsDecomposition_thm N)

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
