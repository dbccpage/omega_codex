import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.TraceGrowth
set_option autoImplicit false
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

theorem ArtinGalois.EN.nOpsKeep_holds : ArtinGalois.EN.NOpsKeep := by
  unfold ArtinGalois.EN.NOpsKeep
  intro hM hB hO hD a ε r hL F K _ _ _ _ _
  refine ⟨fun φ' φ h => ⟨ArtinGaloisProofs.SmallnessUnderOperations.ind_small hM h, hD a ε r hL F K φ' φ h, ArtinGaloisProofs.SmallnessUnderOperations.ind_poly hM h,
      fun b hb => ArtinGaloisProofs.SmallnessUnderOperations.ind_dat hM h hb⟩,
    fun φ φ' h => ⟨ArtinGaloisProofs.SmallnessUnderOperations.res_small hM h, fun hd => ArtinGaloisProofs.SmallnessUnderOperations.det_character_restrict hM hO hB.hk hL h hd,
      ArtinGaloisProofs.SmallnessUnderOperations.res_poly hM h, fun b hb => ArtinGaloisProofs.SmallnessUnderOperations.res_dat hM h hb⟩,
    fun φ ψ η h => ⟨fun hφ hψ => ArtinGaloisProofs.SmallnessUnderOperations.detOK_tensor_family hM hO hB.tw hB.hk hL h hφ hψ,
      ArtinGaloisProofs.SmallnessUnderOperations.poly_tensor h, fun a' b' ha hb => ArtinGaloisProofs.SmallnessUnderOperations.hasDat_tensor h ha hb⟩,
    fun φ ψ η h => ⟨fun hφ hψ => ArtinGaloisProofs.SmallnessUnderOperations.det_character_add hM hO hB.tw hB.hk hL h hφ hψ,
      fun a' b' ha hb => ArtinGaloisProofs.SmallnessUnderOperations.add_dat h ha hb⟩,
    fun φ η => ⟨fun h => ⟨ArtinGaloisProofs.SmallnessUnderOperations.dual_small h, fun hd => ArtinGaloisProofs.SmallnessUnderOperations.det_character_dual hM hO hB.tw hB.hk hL h hd⟩,
      fun h hs => ArtinGaloisProofs.SmallnessUnderOperations.small_of_hecke_twist hM hO hB.hk hL h hs, ArtinGaloisProofs.SmallnessUnderOperations.small_poly⟩,
    fun φ ψ a' b' ha hb => ArtinGaloisProofs.SmallnessUnderOperations.near_iff hM ha hb⟩
