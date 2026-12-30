import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SchurLemma
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BorelEquivariantFunctional

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def archVectorDerivWord (A : UniformInfinitePlaces k 𝕜 ι) (w : List (ι × Fin n × Fin n × Bool)) (v : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n := w.foldr (fun p => vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2) v
def complexKernelOperatorProd [MeasurableSpace 𝕜] (μ : Measure 𝕜) (A : UniformInfinitePlaces k 𝕜 ι) (F : ι → GL (Fin n) 𝕜 → ℂ) (v : G k n → ℂ) : G k n → ℂ := (Finset.univ : Finset ι).toList.foldr (fun i w => cJ μ A i (F i) w) v
structure IsPartlyBorelEquivariant (A : UniformInfinitePlaces k 𝕜 ι) (𝒱 : Submodule ℂ (AdelicBoundedContinuous k n)) (ℓ₀ : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ) (S : Finset ι) (x : ι → List CharacterEntry) (τ : AdelicBoundedContinuous k n →ₗ[ℂ] ℂ) : Prop where
  ct : Ctv (DerivativeWordsBound A) 𝒱 τ
  ne : ∃ v ∈ 𝒱, τ v ≠ 0
  em : ∀ i ∈ S, Emb (RepresentationAtInfinitePlace A i) 𝒱 (DerivativeWordsBound A) 0 (x i) τ
  ty : ∀ i ∉ S, ∀ v ∈ 𝒱, ∀ y : GL (Fin n) 𝕜, Uni y → τ (RepresentationAtInfinitePlace A i y v) = ek (sup 0 y) * τ v
  ks : ∀ v ∈ 𝒱, (∀ y : GL (Fin n) (RankinSelbergDefinitions.EE k), ℓ₀ (RankinSelbergDefinitions.RightTranslationOperator₂ (jE y) v) = 0) → τ v = 0

end GeneralLinearForms.ArchimedeanModels
