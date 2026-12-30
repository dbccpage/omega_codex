import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.SquareIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def InverseTransposeVectorSmooth : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (v v' : AdelicBoundedContinuous k n), (∀ g, v' g = v (transposeInverse₃ g)) → IsSmoothVector₃ v → IsSmoothVector₃ v'
def DualWhittakerFunctionGrowth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (c : 𝕜) (W : GL (Fin n) 𝕜 → ℂ), IsWhittakerTypeWithGauges c W → IsWhittakerTypeWithGauges (-c) fun g => W (wl n * transposeInverse₃ g)

end GeneralLinearForms.ArchimedeanParameters
