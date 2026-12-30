import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField

namespace GeneralLinearForms.Proofs₂.FieldTowerSteps

theorem main : GeneralLinearForms.RecurrencesAndSeparation.St_cs := by
  intro K _ _
  refine ⟨fun m _ => ⟨CyclotomicField m K, inferInstance, IsCyclotomicExtension.numberField {m} K _, inferInstance, inferInstance⟩, ?_⟩
  intro d T K' _ _ _ _
  refine Or.inl ⟨IsCyclotomicExtension.isGalois T K K', ?_⟩
  have hc := IsCyclotomicExtension.isMulCommutative T K K'
  exact Group.isSolvable_of_comm (fun a b => hc.is_comm.comm a b)

end GeneralLinearForms.Proofs₂.FieldTowerSteps
