import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Model
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.MembersAndBaseChange
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.SymmetricExteriorPowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.GroupAndPlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Transfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Varieties
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.ArtinSum
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open GeneralLinearForms.MainStatements₂.GoodField₂ in
theorem GeneralLinearForms.MainStatements₂.goodOf [GeneralLinearForms.Footing] : GeneralLinearForms.MainStatements₂.GoodResult :=
  GoodField₂.glue s_stage s_mem s_powers GoodField₂.s_group GoodField₂.s_places GoodField₂.s_transfers GoodField₂.s_variety fun F _ _ g k _ => GoodArtin.core F g k.level k.sum

theorem GeneralLinearForms.MainStatements₂.good : GeneralLinearForms.MainStatements₂.GoodResult := @GeneralLinearForms.MainStatements₂.goodOf GeneralLinearForms.Footing.free
