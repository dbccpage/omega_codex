import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicStep.UnitarySupportCases
set_option autoImplicit false
open NumberField

theorem ArtinGalois.StepBoundSupport.stepBdS_holds : ArtinGalois.StepBoundSupport.StepBdS := by
  unfold ArtinGalois.StepBoundSupport.StepBdS
  intro k k' _ _ d s σ η C hd hk w A A' uA uA' hW
  by_cases sv : AutomorphicTensorProduct.SplitIn C.le (AutomorphicTensorProduct.und C.le w)
  · exact ArtinGaloisProofs.stepBdS.split_case C hd hk uA uA' hW sv
  · exact ArtinGaloisProofs.stepBdS.support_exponent_zero_iff_of_not_split C hd uA uA' hW sv
