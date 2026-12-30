import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.GeneratorShift
set_option autoImplicit false
open ArtinGalois.Fam ArtinGaloisProofs.DegreeOneLocalUnits

theorem ArtinGalois.Fam.WeightGaloisAction.rankinSelbergTowerBounds_holds : ArtinGalois.Fam.WeightGaloisAction.SplitWeightSpaceProduct := by
  unfold ArtinGalois.Fam.WeightGaloisAction.SplitWeightSpaceProduct
  intro _ B D D' A A' f Y _ hD hT hS
  have hT' := placesAboveFormTorsors_of_torsor Y hS hT
  refine ⟨(Req Y hS hT').symm, fun x => ?_, fun x => ?_⟩
  · rw [shift_eq Y hS hT' hD x, ← Req_apply, ContinuousMulEquiv.symm_apply_apply]
  · obtain ⟨z, rfl⟩ := (Req Y hS hT').surjective x
    rw [ContinuousMulEquiv.symm_apply_apply, Req_apply, norm_Rb_fst_eq_prod]
