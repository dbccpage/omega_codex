import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DecompositionTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DecompositionTower.ClassSumLinearity

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem hasWeakLevelTower_of_linearLevelIsDecomposition (N : leafBundle S L Y) (hS : classSplittingTheorem) (hI : almostInvariantTheoremMonomial)
    (hP : directImagesExist N) (hW : W4Norm S) (hT : S.taAreMonomialVariables) (hTT : openSubgroupLatticeActionStatement S)
    (hLvl : linearLevelIsDecomposition N) : hasWeakLevelTower N :=
  hasWeakLevelTower_of_levelClassSumsLinear N hS hI hP hW hT hTT hLvl (levelClassSumsLinear_thm N)

theorem hasLevelTower_of_linearLevelIsDecomposition (N : leafBundle S L Y) (hS : classSplittingTheorem) (hI : almostInvariantTheoremMonomial)
    (hP : directImagesExist N) (hW : W4Norm S) (hT : S.taAreMonomialVariables) (hTT : openSubgroupLatticeActionStatement S)
    (hLvl : linearLevelIsDecomposition N) : hasLevelTower N :=
  tower_of_W N (hasWeakLevelTower_of_linearLevelIsDecomposition N hS hI hP hW hT hTT hLvl)

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
