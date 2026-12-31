import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.HolonomyTheorem

namespace AbsoluteGrothendieck.TM
variable (p : ℕ) [Fact p.Prime]

theorem noNegativeWeightWithLift_holds : NoNegativeWeightWithLift p :=
  HolonomyTower.holonomyAssembly_of_weightOneOccurs p (OpenSubgroupModule.weightOneOccurs_holds₂ p) (OpenSubgroupModule.metabelianModulesExist_holds p) (OpenSubgroupModule.eigenbasisWeightCount_holds p) (OpenSubgroupModule.twistedConjugationAction_holds p) (OpenSubgroupModule.separatedSubgroupShrinking_of_classesOnLine p (AbsoluteGrothendieck.DiscClassDeformation.classesOnLine_holds p))
    (AbsoluteGrothendieck.LeafAlmostInvariantDescent.thickLeafTheorem_holds p) (AbsoluteGrothendieck.DiscClassDeformation.classesOnLine_holds p) (AbsoluteGrothendieck.DiscClassDeformation.eigenbasisBaseChange_holds₂ p) (AbsoluteGrothendieck.DiscClassDeformation.discClass_deformation_holds p) (T0.t0_Blk p)

theorem noNegativeWeightOfEigenbases_holds : AuxiliaryGroupStatement p := (OpenSubgroupModule.LocalDataAssembly₂.reductionToTorsionEigenbases_holds p (OpenSubgroupModule.hasEigenbases_of_jetsHodgeTate p) (noNegativeWeightWithLift_holds p)).2.2
theorem noNegativeWeightOfMetabelianJets_holds : NoNegativeWeightOfMetabelianJets p := (OpenSubgroupModule.LocalDataAssembly₂.reductionToTorsionEigenbases_holds p (OpenSubgroupModule.hasEigenbases_of_jetsHodgeTate p) (noNegativeWeightWithLift_holds p)).2.1

end AbsoluteGrothendieck.TM
