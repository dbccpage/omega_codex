import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RealGammaFactors
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.OpenCellSections
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliOperator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def St_lvl : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k),
  μ.IsAddHaarMeasure → Eigen f → ∃ v₀ : G k f.n → ℂ, InCuspidalClass f v₀ ∧ ∀ (i : ι) (F : GL (Fin f.n) 𝕜 → ℂ), ArchimedeanModels.IsRapidlyIntegrableKernel μ F →
    (∀ g' g, ArchimedeanModels.cJ μ A i F (fun y => f.φ (y * g')) g = 0) → ∀ g' g, ArchimedeanModels.cJ μ A i F (fun y => v₀ (y * g')) g = 0

end GeneralLinearForms.ArchimedeanParameters
