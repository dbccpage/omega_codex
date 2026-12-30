import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.RepresentedSystems
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionInStages
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ProjectionFormula
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.SystemProperties
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionAndRestriction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.HeckeCharacterCombinationFactor

namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.Soluble

theorem s_scene : SettingExists := fun C =>
  have ⟨L, _, _, Θ, M, hE, liftingCondition, tied, cond, ⟨P⟩⟩ := s_tied C
  have r := s_rules C L Θ hE
  ⟨⟨M, P, _, C, cond, liftingCondition, tied, r, s_move s_stages s_proj M _ liftingCondition tied r, s_factor GoodFieldModel.s_lrInd _ r⟩⟩

end GeneralLinearForms.OneLevel
