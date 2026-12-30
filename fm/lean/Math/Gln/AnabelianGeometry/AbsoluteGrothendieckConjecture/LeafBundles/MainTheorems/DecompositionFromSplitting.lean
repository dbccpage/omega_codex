import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.MainTheorems.DecompositionFromTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DecompositionTower.FromSplittingInvariance

namespace AbsoluteGrothendieck.LeafBundles.Top

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

theorem leafBundleSplittingTheorem_of_classSplittingTheorem (hS : AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split.classSplittingTheorem) : leafBundleSplittingTheorem :=
  leafBundleSplittingTheorem_of_towerOfSplitting hS fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ N hS' hI hP hW hT hTT =>
    AbsoluteGrothendieck.LeafBundles.ClassDecomposition.tower_full N hS' hI hP hW hT hTT

end AbsoluteGrothendieck.LeafBundles.Top
