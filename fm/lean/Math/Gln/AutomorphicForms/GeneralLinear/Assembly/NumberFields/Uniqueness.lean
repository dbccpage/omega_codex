import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.AllNumberFields
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground Uniq

theorem uniquenessAllFieldsImplication_holds : UniquenessAllFieldsImplication := by
  intro cr im wp sep K _ _ α β hα hβ h
  refine sep K α β hα.1 hβ.1 fun e he => (wp ℚ _ _ (hα.2 e he) (hβ.2 e he)).2.1 ?_
  have n1 := (cr K).norm e he
  refine (im K _ _ (tempered_twist n1 hα.1)).2.1 (tempered_twist n1 hβ.1) ?_
  unfold Close HasMeanInnerProduct at h ⊢
  convert h using 2 with v
  simp only [Pi.sub_apply, tr_tw, ← sub_mul, mul_conj, normSq_mul, normSq_eq_norm_sq (e v), n1, one_pow, mul_one]

end GeneralLinearForms.LanglandsGroupStatements
