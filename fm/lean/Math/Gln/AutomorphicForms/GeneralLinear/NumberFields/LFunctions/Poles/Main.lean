import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.PrimeSums
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.PartialOrders
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.OrdersOnLine
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.CompleteLFunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Lifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.PairsSquaresAdjoint
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.GaloisForm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.PairPole

namespace GeneralLinearForms.Link.LFunctionPoles₂

theorem poleHypothesesForAll : PoleHypothesesForAll₂ := fun K _ _ _ _ _ _ _ _ Λ a => ⟨s_sums K, oneParameterFrequencies_holds, s_main K (s_sums K), s_flow Λ, s_part s_order (s_sums K) Λ, s_rep a⟩

theorem final : End := end_of poleHypothesesForAll (fun _ _ _ _ _ _ _ _ _ _ k _ _ => ⟨s_lifts k, s_pairs k, s_squares k, s_adjoint k⟩) (fun K _ _ => s_whole K) s_gal

theorem pairPole (t : AdelicTransferComparison.Transfers) (K : Type) [Field K] [NumberField K] : PairPole K := pairPole_of final t K

end GeneralLinearForms.Link.LFunctionPoles₂
