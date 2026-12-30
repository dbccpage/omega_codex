import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.IdeleClassGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.HeckeCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.ArtinMaps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.FinitePlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.ArtinReciprocityTransfer
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Quotient
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.NormsAndConjugation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.CocycleExtension
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.FiniteLevel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.WeilGroupLimit
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.ImageClass
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.GlobalParameter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.ArtinUnitaryRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.NonUnitaryRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.UnitaryCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Members

namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.Cuspidal (s_char s_mem)

theorem joinWeil : JoinWeil :=
  have h4 := s_local s_hecke
  have h7 := s_rules s_ideles
  have h12 := s_infty s_hecke
  glue (s_artin s_char s_mem s_hecke) h4 (weilForm_artin_law s_ideles s_hecke h4) s_quot (s_limit s_ideles h7 (s_level s_ideles s_hecke h7 s_cocycle)) h12
    (s_lifts s_char s_mem s_hecke h4 (s_class s_ideles h7) (s_param s_hecke h4 h12)) s_artinWeil s_unbounded

end GeneralLinearForms.WeilForms
