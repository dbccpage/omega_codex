import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.EigenformGL2
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.PrimePowerHeckeOperators
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.ClassicalAdelicCorrespondence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.UEigenvector
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.ConstantFunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RamanujanTau
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.DiscriminantForm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.DiscriminantSatoTate
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.WeierstrassEquations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.WeightOneExponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.EllipticCurves
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.VarietiesFromTransfers

namespace GeneralLinearForms.Examples₂

theorem dictionary : AutomorphicFormDictionary := classicalAdelicEigenformStep_holds (s_one ℚ) fun _ χ b f => s_pow χ b f
theorem forms : Forms := s_forms (s_one ℚ) dictionary (s_sharp ℚ) (s_const ℚ (s_cos ℚ)) s_tau
theorem examples : Examples := ⟨dictionary, forms, s_ends forms.discriminant, s_curves⟩
theorem elliptic_of : MainTheorems₃.Result → MainTheorems₃.Varieties → Elliptic := s_ell fun K _ _ => s_exp K (s_const K (s_cos K))
theorem elliptic (t : AdelicTransferComparison.Transfers) : Elliptic := elliptic_of (MainTheorems₃.all t).1 (MainTheorems₃.all t).2

end GeneralLinearForms.Examples₂
