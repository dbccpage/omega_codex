import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.ChebotarevFiniteImages
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.Members
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.LowerPowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CommutantLieAlgebra
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CasimirTopEigenspace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.SymmetricPowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.LarsenAlternative
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.SelfTwistsInvariantForms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.OrthogonalExteriorPowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.SymmetricPowersDimensionTwo
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.ExteriorSquareDimensionFour
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.SymmetricExteriorPowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.FrobeniusReciprocity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.AbelianExtensions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.BurnsidePrimeDegree
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.PrimeDegreeBaseChange
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.MackeyCriterion

namespace GeneralLinearForms.Cuspidal

theorem joinCusp : JoinCusp :=
  have t := s_tensor s_char
  have d := s_down s_char t
  have f := s_form s_char t
  glue MainTheorems₃.partial_all_number_fields_of_transfers cuspidalSum_of_has s_extra s_char s_mem characterSystemCorrespondenceAllFields_holds d (s_sym s_char t s_lie (s_casimir s_char t)) (s_full s_char t) f (s_orth s_char t s_lie f) (s_two s_char d) (s_four s_char)
    s_powers s_recip s_abelian s_burnside s_prime

theorem joinMackey : JoinMackey := fun t =>
  have m := s_mem (s_extra t).choose
  ⟨MackeyCriterion.mackey m (s_recip (MainTheorems₃.partial_all_number_fields_of_transfers t) m).1, MackeyCriterion.products m⟩

end GeneralLinearForms.Cuspidal
