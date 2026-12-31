import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
open ArtinGalois.Par
noncomputable section
theorem ArtinGalois.EN.nOpsEx_holds : ArtinGalois.EN.NOpsEx := by
  unfold ArtinGalois.EN.NOpsEx
  intro _ a ε r _ F K _ _ _ _ _
  exact ⟨fun φ ψ => ⟨ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ φ ψ, ArtinGaloisProofs.LocalParameterResInd.ex_dual φ, ArtinGaloisProofs.LocalParameterResInd.ex_add φ ψ, ArtinGaloisProofs.LocalParameterResInd.ex_dat φ,
      ArtinGaloisProofs.LocalParameterResInd.ex_res φ⟩,
    ArtinGaloisProofs.LocalParameterResInd.ex_ind,
    fun φ ψ η η' => ⟨ArtinGaloisProofs.LocalParameterResInd.tensor_family_unique_and_comm, ArtinGaloisProofs.LocalParameterResInd.uni_dual, fun h =>
      ⟨ArtinGaloisProofs.LocalParameterResInd.family_iso_symm h, ArtinGaloisProofs.LocalParameterResInd.sameSemisimplification_of_family_iso h, ArtinGaloisProofs.LocalParameterResInd.tensor_of_family_iso h, fun S => ArtinGaloisProofs.LocalParameterResInd.ofSum_of_family_iso h⟩⟩,
    fun φ' φ ψ h => ArtinGaloisProofs.LocalParameterResInd.uni_ind h,
    fun φ φ' ψ' h => ArtinGaloisProofs.LocalParameterResInd.uni_res h,
    fun f φ => ArtinGaloisProofs.LocalParameterResInd.single_iff⟩
