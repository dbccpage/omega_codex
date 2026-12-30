import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SymmetricBumpOperator

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def WhittakerZetaHolomorphyHalfPlane : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (W : GL (Fin n) 𝕜 → ℂ), IsSelfDualMeasure μ → NuK ν → IsWhittakerTypeWithGauges 1 W → IsWeightedSquareIntegrable μ ν W → ∃ ε : ℝ, 0 < ε ∧ ∀ (Ψ : 𝓢(Mx n 𝕜, ℂ)) g, DifferentiableOn ℂ (fun s : ℂ => GodementJacquetIntegralLeft μ (MonoidHom.id _) W Ψ (0, s) g) {s | 1 / 2 - ε / 2 < s.re}
def DualWhittakerZetaHolomorphyHalfPlane : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (W : GL (Fin n) 𝕜 → ℂ), IsSelfDualMeasure μ → NuK ν → IsWhittakerTypeWithGauges 1 W → IsWeightedSquareIntegrable μ ν (fun g => W (wl n * transposeInverse₃ g)) → ∃ ε : ℝ, 0 < ε ∧ ∀ (Ψ : 𝓢(Mx n 𝕜, ℂ)) g, DifferentiableOn ℂ (fun s : ℂ => GodementJacquetIntegralRight μ (MonoidHom.id _) W Ψ (0, s) g) {s | s.re < 1 / 2 + ε / 2}

end GeneralLinearForms.ArchimedeanModels
