import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.FiniteOrderPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.TrivialStepRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Restriction.CommonFactor

namespace ProPGrothendieck.VirtuallySolubleAction
theorem h3_of (bf : BoundedFunctionRingProperties) (_un : SpansStabiliseUniformly) (pe : RisingFamiliesPersist) (sw : SplittingSymmetries) (_yk : YK') (_ul : CommonConstituentsAreRare) (p1 : P1) (p2 : P2) (kt : TracesOfConstantDeformations) (ka : MovingPartHasNonzeroTrace) (lg : LogarithmsOnPolynomialFunctions) (_jz : DerivedLengthBounded) (c0 : C0) (t0 : T0) : H3 :=
  h3_of' trivialStepCharacterConstant_holds constituentPartsRise_holds bf pe sw p1 p2 kt ka lg c0 t0
end ProPGrothendieck.VirtuallySolubleAction
