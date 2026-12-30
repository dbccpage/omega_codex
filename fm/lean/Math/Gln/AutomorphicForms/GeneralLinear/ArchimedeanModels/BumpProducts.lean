import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.HaarMeasureAtInfinity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def BumpProductAsSingleIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (β : ι → Mx n 𝕜 → ℝ), μ.IsAddHaarMeasure → (∀ i, IsSymmetricBumpKernel (β i)) →
  ∃ (_ : MeasurableSpace (Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k))) (_ : BorelSpace (Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k))) (ν : Measure (Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k))) (α : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k) → ℝ), ν.IsAddHaarMeasure ∧ ContDiff ℝ (⊤ : ℕ∞) α ∧ HasCompactSupport α ∧
    tsupport α ⊆ {m | IsUnit m} ∧ ∀ (v : AdelicBoundedContinuous k n) (g : G k n), archKernelOperatorProd μ A β v g = ∫ m, (α m : ℂ) * RankinSelbergDefinitions.orb v m g ∂ν
def SmoothVectorSmoothAtEachPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (v : AdelicBoundedContinuous k n), IsSmoothVector₃ v → IsSmoothAtInfinity₄ A v

end GeneralLinearForms.ArchimedeanModels
