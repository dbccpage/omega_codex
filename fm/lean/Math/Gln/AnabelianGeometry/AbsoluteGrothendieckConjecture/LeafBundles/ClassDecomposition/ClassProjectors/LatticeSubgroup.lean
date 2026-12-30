import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.Lattice

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

theorem imageClosedAddSubgroup_holds : imageClosedAddSubgroup := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S _
  exact ⟨zero_mem_leafClassLattice S, sub_mem_leafClassLattice S, chiTwistedAction_mem_leafClassLattice S, isClosed_leafClassLattice₂ S⟩

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
