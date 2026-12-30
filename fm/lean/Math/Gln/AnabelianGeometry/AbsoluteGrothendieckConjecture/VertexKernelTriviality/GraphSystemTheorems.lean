import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.KernelTriviality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.GraphPropagation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CommonVertexKernel.CommonKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.TwistedCocycles.CountFromGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.Centralisers.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CharacterKernels.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CharacterKernels.CuspElements

namespace AbsoluteGrothendieck.VertexKernelTriviality
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem coprimeAction_holds : CoprimeAction p := CoprimeFixedLifts.coprimeAction_of_prime p
theorem fixedLifts_holds : Lift_Cut p := CoprimeFixedLifts.fixedLifts_of_prime p
theorem cuspElements_holds : Leg_Cut p := CharacterKernels.cuspElements_of_prime p
theorem openSubgroupCharacterKernels_holds : CharacterKernelSetup p := CharacterKernels.characterKernelSetup_holds p
theorem fixedPointFreeQuotient_holds : Z_Cut p := TwistedCocycles₂.exists_fixedPointFree_commutative_quotient p
omit [Fact p.Prime] in
theorem centraliserTheorem_holds : CentraliserTheorem := CharacterCentralisers.centraliserTheorem_holds₄
omit [Fact p.Prime] in
theorem primePowerCharacters_holds : Chr_Cut := CharacterKernels.primePowerCharacters_exist
theorem commonVertexKernelTrivial_holds : CommonVertexKernelTrivial p := CommonVertexKernel.commonVertexKernelTrivial_of_fixedLifts p (fixedLifts_holds p)
theorem vertexGroups_meet_quotient : VertexGroupsMeetQuotient p := CommonVertexKernel.vertexGroupsMeetQuotient_holds p
theorem vertexKernelSecondStep_holds : VertexKernelSecondStep p := tw_two p (fixedPointFreeQuotient_holds p) centraliserTheorem_holds (commonVertexKernelTrivial_holds p) (vertexGroups_meet_quotient p)
theorem vertexKernelThirdStep_holds : VertexKernelThirdStep p := CoprimeFixedLifts.vertexKernelThirdStep_of_fixedLifts p (fixedLifts_holds p)
theorem vertexKernelsTrivial_holds : VertexKernelsTrivial p := vertexKernelsTrivial_of_steps p (cuspElements_holds p) (openSubgroupCharacterKernels_holds p) primePowerCharacters_holds (vertexKernelSecondStep_holds p) (vertexKernelThirdStep_holds p)

end
end AbsoluteGrothendieck.VertexKernelTriviality
