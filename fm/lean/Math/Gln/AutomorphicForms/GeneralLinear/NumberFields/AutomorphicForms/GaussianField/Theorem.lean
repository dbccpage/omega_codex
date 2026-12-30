import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Products
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.InfinitePlace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.CyclotomicInductions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.FejerKernel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.ThreeLinesTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.GrowthCondition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Main

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

theorem s_inf (gr : St_growth) : St_inf := inf_of gr s_family s_fejer s_lines

theorem gauss (tw : St_twisted) (gr : St_growth) : St_moves ∧ (HalfIntegralAtInfinity ℚ ∧ HalfIntegralAtInfinity GaussianRationalField) ∧ Descent.Core :=
  have ⟨aut, te, rk, _⟩ := rational tw
  have mv := s_moves gr aut te rk
  ⟨mv, s_inf gr aut mv, s_core aut mv (s_inf gr aut mv).2 fun _ _ _ _ _ f h a => by apply FormsAsCovers.Summit.Main.geometry <;> assumption⟩

end GeneralLinearForms.NoTransfers
