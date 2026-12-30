import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.FromFourSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.HeckeLaurentPolynomials
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.DeltaOperator
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.ChoiceOfPlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.LocalFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.SupremumToNorm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.AdjointOperator
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.IwahoriWhittaker
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.FirstSupremumBound

namespace GeneralLinearForms.Converse
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Steinberg

theorem delta (k : Type) [Field k] [NumberField k] : St_delta k := s_delta k (s_hecke k)

theorem conv [AdeleTopologyProperties ℚ] : SupercuspidalConverseTheorem :=
  given s_places (delta ℚ) (Converse.s_loc ℚ (s_braid ℚ) (steinbergTwistSinglePlace_holds ℚ) (steinbergKirillov_holds ℚ)) (Converse.s_op ℚ (s_braid ℚ) (Converse.s_norm ℚ) (first_supremum_bound ℚ) (Converse.supremumBoundForClasses_holds ℚ))

end GeneralLinearForms.Converse
