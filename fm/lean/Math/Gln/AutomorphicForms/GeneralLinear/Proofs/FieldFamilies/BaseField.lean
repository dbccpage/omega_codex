import Gln.AutomorphicForms.GeneralLinear.FieldFamilies.TowerLiftsInductions
import Gln.AutomorphicForms.GeneralLinear.FieldClassBasics.CommonLevelPlaces

open NumberField RamanujanSelberg GeneralLinearForms.SatakeSystemBackground
namespace GeneralLinearForms.Proofs₂.FieldFamilyBaseField

theorem main : NumberFieldPlaces.St_q3 → FieldFamilies.St_base := fun a =>
  ⟨FieldClassBasics.fieldClass_liftsAndProducts_of_liftsAndProducts, FieldClassBasics.reach_tower_holds, fun F _ _ r S => (FieldClassBasics.exists_superset_levelPlaces S).imp fun S' x => ⟨x.1, x.2.elim fun N o => FieldClassBasics.reach_tower_holds.2.1 F r N S' o⟩, FieldClassBasics.fieldClass_condition_of_fieldsBelow, FieldClassBasics.s0T a⟩

end GeneralLinearForms.Proofs₂.FieldFamilyBaseField
