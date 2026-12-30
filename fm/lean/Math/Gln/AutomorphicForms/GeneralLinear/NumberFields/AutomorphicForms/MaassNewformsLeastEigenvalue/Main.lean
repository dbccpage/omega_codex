import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.CyclicVector
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.SphericalDerivatives
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.JacquetFunctional
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.ExponentLowering
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.Nonvanishing
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.SphericalNewform
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.FunctionalEquationShifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.StrongApproximation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.CharacterParity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.HeckeOperators
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.AtkinLehner
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.LaplaceEigenvalue
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.SwanExponent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.ArtinConductor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.ComplexConjugation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.SquarefreeLevel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.ExponentOrder
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.LeastWeightFamily
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.SphericalWhittaker.DeterminantMean
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.ClassWeight
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.SymmetricPowers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Main

namespace GeneralLinearForms.Least
theorem spherical : St_sph := s_sph (s_down (s_proj s_cyc) s_mul)
theorem newform : St_one := s_one (s_proj s_cyc) spherical
theorem systems : St_sum := s_sum newform s_sa (characterParityCorrespondence_of newform) (s_hecke (characterParityCorrespondence_of newform))
theorem conjugation : St_conj := s_conj newform s_shift systems (s_lap s_shift systems) (s_artin s_lower)

theorem atkinLehner : AtkinLehner := systems.1
theorem result : Result := ⟨atkinLehner, fun t => ⟨(s_lap s_shift systems t).1, fun K _ _ _ m => (s_artin s_lower t K m).1, (conjugation t).1, s_free systems conjugation t⟩⟩
theorem withWeights : WithWeights := ⟨result, s_lift ClassicalNewforms.adelic newform s_shift systems conjugation (s_weight s_sort (s_low (s_proj s_cyc) s_mul spherical) s_mean)⟩
end GeneralLinearForms.Least
