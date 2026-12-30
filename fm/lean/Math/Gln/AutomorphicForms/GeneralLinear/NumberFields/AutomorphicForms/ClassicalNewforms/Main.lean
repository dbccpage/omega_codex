import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.AtkinLehner
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.BaseData
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.LocalData
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.ComplexConjugation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricPowerData
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.Powers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Series
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.MellinInversion
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.CauchyAxisToHalfPlane
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Booker
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Cusps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.ParametersToNewforms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.BrauerInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.IntegerExponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.ArtinToNewforms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.LiTable
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.IsobaricSums

namespace GeneralLinearForms.ClassicalNewforms
variable (B : Base)
theorem matching : B.St_match := s_match B equation (s_data B) (s_artin B) (s_conj B (s_data B) (s_artin B))
theorem powers : B.St_pow := s_pow B atkinLehner (s_data B) (matching B) (s_sym B (s_data B) (matching B))
theorem fricke : ForAllData St_cauchy := s_cauchy s_space s_bessel s_series (s_invert s_bessel s_series)
theorem modular : St_conv B := s_conv B s_four formSpaceCharacterization hecke_ops equation atkinLehner (s_data B) s_series (bookerConverseModularity₂ s_four s_series fricke) (s_cusps s_four s_series fricke) (s_dir B s_semi)
theorem converse : Converse := s_base.elim fun B => s_bij B atkinLehner (s_artin B) (s_conj B (s_data B) (s_artin B)) (modular B)
  (s_int B (fun _ _ _ _ _ _ _ => seven B) (s_data B) (s_artin B) s_brauer)

theorem newforms : Newforms := s_base.elim fun B => ⟨atkinLehner, (matching B).1, converse, (s_table B (matching B)).1, (powers B).1, (powers B).2.1⟩
theorem parameters : ∃ B : Base, B.St_match ∧ St_conv B ∧ St_table B := s_base.elim fun B => ⟨B, matching B, modular B, s_table B (matching B)⟩
theorem adelic : St_auto := s_base.elim fun B => s_auto B equation (powers B) (s_table B (matching B)).1
end GeneralLinearForms.ClassicalNewforms
