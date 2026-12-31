import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.LaurentPolynomials
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.ShellSeries
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.QuotientByLFactor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.FourierTransforms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.LocalModel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.MatrixCoefficients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.LocalComponent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.LFactor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquet.EpsilonFactor

namespace GeneralLinearForms.GodementJacquetLocalFactors
section
variable (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K]
theorem factor : St_factor K :=
  s_factor K (s_laurent K) (s_series K (s_laurent K)) (s_quotient K (s_laurent K)) (s_fourier K) (s_model K) (s_coeffs K (s_model K)) (s_roots K)
theorem epsilon : EpsilonFactors₂.LocalDataRules K → EpsilonFactors K :=
  s_epsilon K (s_quotient K (s_laurent K)) (s_fourier K) (s_model K) (s_coeffs K (s_model K)) (s_roots K) (factor K)
    (s_diagonal K (s_laurent K) (s_series K (s_laurent K)) (s_quotient K (s_laurent K)) (s_fourier K) (s_model K) (s_coeffs K (s_model K)) (s_roots K) (factor K))
end

theorem free : Free := fun K _ _ =>
  have := Main.Top.s_Ra_adelesLocallyCompact K
  ⟨s_components K (s_model K) (s_coeffs K (s_model K)), (factor K).1⟩

end GeneralLinearForms.GodementJacquetLocalFactors
