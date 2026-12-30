import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Cells
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.RightInvariance
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.HoweVectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.MirabolicSupport
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.IntegralMatrices
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalisedDatum
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Stability
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Monomials
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LaurentSeries
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.WhittakerModels
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.TwistFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.ChevalleyCongruenceTheorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.DeepHeckeCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.Unfolding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.EulerProduct
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.PoissonSummation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.PatternMeans
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.ArchimedeanColumnIntegral
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.RootExchange
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.FactorisedWhittakerFunctions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.GlobalEquation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalEquation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.FactorsOfProduct
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.ResidueDegrees
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.InverseRootsUnique
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Locality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Injectivity

namespace GeneralLinearForms.Pairs
section
variable (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K]
theorem models : St_models K := s_models K (s_howe K) (s_mirabolic K)
theorem monomials : St_monomials K := s_monomials K (s_cells K) (s_invariant K) (s_howe K) (s_mirabolic K)
theorem stable : St_stable K := s_stable K (s_cells K) (s_howe K) (s_localised K (s_mirabolic K) s_matrices)
theorem global : St_global K :=
  s_global K (s_cells K) (models K) (s_unfold K) (s_euler K) (s_poisson K) (s_exchange K (s_series K) (s_patterns K) (s_vector K)) (factorisedWhittakerSpace₂ K)
theorem factors : St_factors K := s_factors K (monomials K) (s_series K) (models K) (s_twists K)
  (s_equation K (stable K) (monomials K) (s_series K) (models K) (s_twists K) (s_characters K (s_chevalley K)) (global K))
end

theorem result (t : AdelicTransferComparison.Transfers) : Result :=
  result_of (fun K _ _ _ => ⟨factors K, s_degrees K, s_locality K (factors K), s_injective K (s_invariant K) (factors K) (s_rootsUnique K)⟩) t

end GeneralLinearForms.Pairs
