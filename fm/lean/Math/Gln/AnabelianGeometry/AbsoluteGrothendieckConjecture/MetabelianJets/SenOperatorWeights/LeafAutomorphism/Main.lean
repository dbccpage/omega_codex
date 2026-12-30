import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.LeafAutomorphism.SemilinearAutomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.LeafRestriction

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.LeafAutomorphism
open AbsoluteGrothendieck.OpenSubgroupModule
set_option autoImplicit false

theorem twistedConj_acts_on_leaves (p : ℕ) [Fact p.Prime] : TwistedConjugationOfCommutation p :=
  twistedConj_acts_on_leaves_of_restriction_mem fun _ _ _ G _ hl _ hr f => CoboundaryClassNorm.leafRestriction_zA_mem_Hl G.io_norm hl hr f

end AbsoluteGrothendieck.TM.OpenSubgroupModule.LeafAutomorphism
