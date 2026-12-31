import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.KernelsOnClasses

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

def TranslateDerivativesSmooth : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (M : (Ad k)ˣ) (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k f.n)), IsClosedInvariantFormSpace f M 𝒰 → (∀ v, v ∈ 𝒱 ↔ v ∈ 𝒰 ∧ IsSmoothVector₃ v) → ∀ (i : ι) (w : List (ι × Fin f.n × Fin f.n × Bool)), ∀ v ∈ 𝒱,
  ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Mx f.n 𝕜 => if h : IsUnit (of y) then archVectorDerivWord A w (RepresentationAtInfinitePlace A i h.unit v) else 0) {y | IsUnit (of y)} ∧
  ∀ (p : Fin f.n × Fin f.n × Bool) (g : GL (Fin f.n) 𝕜), HasDerivAt (fun t : ℝ => archVectorDerivWord A w (RepresentationAtInfinitePlace A i (g * (Matrix.isUnit_exp ((t : 𝕜) • single p.1 p.2.1 (if p.2.2 then (RCLike.I : 𝕜) else 1))).unit) v))
    (archVectorDerivWord A w (RepresentationAtInfinitePlace A i g (vectorDerivative (RepresentationAtInfinitePlace A i) p v))) 0

end GeneralLinearForms.ArchimedeanModels
