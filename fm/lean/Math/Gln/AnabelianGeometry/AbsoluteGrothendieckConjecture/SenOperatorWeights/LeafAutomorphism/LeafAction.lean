import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.LeafAutomorphism.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.LeafRestriction

namespace AbsoluteGrothendieck.OpenSubgroupModule.LeafAutomorphism₂
set_option autoImplicit false

theorem twisted_conj_acts_on_leaf (p : ℕ) [Fact p.Prime] : TwistedConjugationOfIdentities p :=
  leafAutomorphism_of_leafRestriction_mem fun _ _ _ G _ hl _ hr f => CoboundaryClassNorm.leafRestriction_zA_mem_Hl G.io_norm hl hr f

end AbsoluteGrothendieck.OpenSubgroupModule.LeafAutomorphism₂
