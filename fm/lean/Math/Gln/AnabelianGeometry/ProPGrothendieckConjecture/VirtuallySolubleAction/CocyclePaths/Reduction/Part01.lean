import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Reduction.Part02

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology
theorem noCommonConstituentGeneralPairs_of_properties (tv : TrivialStepCharacterConstant) (_ : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) : NoCommonConstituentGeneralPairs := DO_of_TV tv
end ProPGrothendieck.VirtuallySolubleAction
