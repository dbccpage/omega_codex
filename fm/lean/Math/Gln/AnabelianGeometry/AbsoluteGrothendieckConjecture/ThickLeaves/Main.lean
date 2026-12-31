import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Deformation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.Main

namespace AbsoluteGrothendieck.T0
variable (p : ℕ) [Fact p.Prime]

theorem t0_Blk : SimpleObjectsUpToTwist p := HolonomyTower.simpleObjectsUpToTwist_of_classesOnLine_of_baseExtension p (DiscClassDeformation.classesOnLine_holds p) (DiscClassDeformation.thickLeafBaseExtensionLemma_holds p)

theorem t0_main : ThickLeavesTheorem p :=
  OpenSubgroupModule.w90_T_of p (HolonomyTower.holonomyAssembly_of_weightOneOccurs₂ p) (LeafAlmostInvariantDescent.thickLeafTheorem_holds p) (DiscClassDeformation.classesOnLine_holds p) (DiscClassDeformation.eigenbasisBaseChange_holds₂ p) (DiscClassDeformation.discClass_deformation_holds p) (t0_Blk p)

end AbsoluteGrothendieck.T0
