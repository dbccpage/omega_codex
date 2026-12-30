import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WeakProductsAndTheta
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RealGammaFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def RealQuadraticExtensionExists : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], Module.finrank ℚ F = 1 → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E), IsTotallyReal E ∧ IsGalois F E ∧ Module.finrank F E = 2 ∧ 1 < Module.finrank ℚ E

end GeneralLinearForms.ArchimedeanConverse
