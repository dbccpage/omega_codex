import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.IwahoriWhittaker
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LocalFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.LowerBlockOperators
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Limit
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.PointwiseBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.SupremumToNorm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.FirstSupremumBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.SecondSupremumBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.AdjointOperator

namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground

theorem converse (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_converse k :=
  converse_of k (s_loc k (s_braid k) (steinbergTwistSinglePlace_holds k) (steinbergKirillov_holds k)) (s_op k (s_braid k) (s_norm k) (first_supremum_bound k) (second_supremum_bound k)) (s_point k) (s_limit k (s_ht k) (s_ready k (s_fac k)))
theorem potential_of_covered (j : ∀ (k : Type) [Field k] [NumberField k], Covered k .univ) :
    (∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K) → Descent.Potential := potential_of converse j

end GeneralLinearForms.Steinberg
