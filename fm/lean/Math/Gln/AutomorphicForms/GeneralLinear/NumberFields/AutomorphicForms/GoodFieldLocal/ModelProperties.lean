import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.InducedCharacterMeans
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.EmbeddingsAndPlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.PlaceOfEmbedding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.WellDefined
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.UnramifiedParameter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.SphericalCriterion
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLifts.BaseChange

open RamanujanSelberg

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem localParametersOfInduction_holds : ModelHypothesesOfLocalFactorInduction := fun li M => by
  have r := s_rules M
  have n := embeddingsMatchPlaces_of_embeddingsAndPlaces li M r (embeddingsAndPlaces_of_rules M r)
  have w := s_well M r n
  have g := s_good M r n w
  refine ⟨r, n, w, g, s_base M r n w g, fun K _ _ p t Y γ h ok => ?_, fun K _ _ p t v γ h ok hv => ?_, s_sph M r n w g⟩
  · obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ⟨((r K).1.sat Y γ h).1, ok⟩
    obtain ⟨J, hJ⟩ := ((r K).2.2.2 p).1.hom t
    obtain ⟨ρ, c, un, e⟩ := ((r K).2.2.1.dim φ γ Y hφ h).1
    exact ⟨ρ.comp J.toMonoidHom, c.comp J.continuous, fun _ => un _, fun x => by rw [w K φ γ hφ]; exact (e _).trans (hJ φ x).symm⟩
  · obtain ⟨φ, hφ⟩ := (M.aut K γ).1 ⟨h, ok⟩
    rw [w K φ γ hφ]
    exact (((n K).2 p t).2 v hv).2 φ γ hφ

end GeneralLinearForms.GoodFieldModel
