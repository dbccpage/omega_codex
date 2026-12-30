import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top

theorem goodField_rat : GoodField ℚ :=
  ⟨weakInduction_of_hasInduction (s_SphericalVectors_St_hI1 ℚ ℚ (Module.finrank_self ℚ)), weakBaseChange_of_hasLift (s_SolubleTowerLemmas_weakLiftsDegreeOne ℚ ℚ (Module.finrank_self ℚ))⟩

end GeneralLinearForms.GoodFieldModel
