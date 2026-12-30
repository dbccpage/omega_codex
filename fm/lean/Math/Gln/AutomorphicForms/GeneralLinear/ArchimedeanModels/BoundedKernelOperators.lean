import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ZetaDerivatives

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def IntegrableKernelOperatorBounded : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (i : ι) (F : GL (Fin n) 𝕜 → ℂ), μ.IsAddHaarMeasure → Continuous F → IGc μ F →
  (∀ (w : AdelicBoundedContinuous k n) g, IGc μ fun x => F x * w (g * jA A i x)) ∧ (∀ (a : ℂ) (w w' : AdelicBoundedContinuous k n), cJ μ A i F ((a • w + w' : AdelicBoundedContinuous k n) : G k n → ℂ) = a • cJ μ A i F w + cJ μ A i F w') ∧
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (w : AdelicBoundedContinuous k n) g, ‖cJ μ A i F w g‖ ≤ K * ‖w‖

end GeneralLinearForms.ArchimedeanModels
