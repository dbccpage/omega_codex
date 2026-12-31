import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.OpenNormalNonCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.OpenSubgroupClasses.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem treeForOpenNormalSubgroup_of_coboundaryFixesVertex (hF : CoboundaryFixesVertex p) : TreeForOpenNormalSubgroup p := lvl_of' p hF (AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters.classSpaceOverOpenNormal_holds p)
end
end AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries
