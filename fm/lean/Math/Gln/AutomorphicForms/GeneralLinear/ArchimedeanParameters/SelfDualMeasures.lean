import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RealGammaFactors
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.OpenCellSections

open MeasureTheory

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.ArchimedeanWhittaker

def St_sd : Prop := (∃ μ : Measure ℝ, IsSelfDualMeasure μ) ∧ ∃ μ : Measure ℂ, IsSelfDualMeasure μ

end GeneralLinearForms.ArchimedeanParameters
