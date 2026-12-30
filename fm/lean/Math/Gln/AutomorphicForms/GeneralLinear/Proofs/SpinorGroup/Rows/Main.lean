import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Rows.Determinant

namespace GeneralLinearForms.Proofs₂.SpinorRows
open GeneralLinearForms.SpinorDefinitions

theorem main : GeneralLinearForms.SpinorGroup.St_rel → GeneralLinearForms.SpinorGroup.St_row := by
  intro _ R _ n γ
  exact ⟨fun A B h0 hA hB => uniq γ A B h0 hA hB,
    fun hγ => ⟨rowMatrix_row_empty γ, fun i => row_eq γ hγ i, fun h => det_proj γ hγ h⟩⟩

end GeneralLinearForms.Proofs₂.SpinorRows
