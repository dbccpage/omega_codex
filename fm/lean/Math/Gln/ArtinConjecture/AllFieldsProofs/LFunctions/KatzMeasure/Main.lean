import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Reduction
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.EulerProductFactorisation.Assembly
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.Assembly
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.Z.Final
open ArtinAllFieldsProofs.Z
theorem target_of_inputs (hr : B.InputRec) (ht : B.InputTate) (hl : B.InputLocIndex) : Target :=
  target_of B.headEulerProdJoin_holds B.headGammaProdJoin_holds hr ht hl
end ArtinAllFieldsProofs.Z.Final
