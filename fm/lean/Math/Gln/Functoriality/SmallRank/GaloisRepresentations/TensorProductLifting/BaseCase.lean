import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TrivialCharacter
import Gln.Functoriality.SmallRank.NumberFields.Towers.InertCyclicStep
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.WeakTensorSupports

namespace PolarisedDeformation
theorem IsobaricInputs.seed (I : IsobaricInputs) (g : GaloisRepresentationAtSplitPlace) : Seed :=
  PolarisedDeformation.seed hi.seedIn (da.aiT I.sp) I.baseChangeExists_holds (I.attachedRepresentation_of_galois g) I.up K.ch K.sim I.lo I.glob
    (hi.bcCop I.glob I.bc I.desc) (hi.killI I.sp I.locBC2)
theorem IsobaricInputs.lg (I : IsobaricInputs) (a : AutomorphicTensorProduct.GammaComparisonOfEqualSatake) (b : AutomorphicTensorProduct.SupportCharsFromGamma) (c : BaseChangeAndInduction.DivLoc) : K.WeakTensorLocalConsequences := K.lg I.sp a b c
end PolarisedDeformation
