import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.FirstRowVectorFields

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

def ConvolvedKernelMellinTransforms : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (κ : 𝕜ˣ → ℂ) (x : CharacterEntry), IsSelfDualMeasure μ → IsRapidDecayAtZeroAndInfinity κ → (∃ s, UnitsMellinTransform μ κ (0, s) ≠ 0) →
  (IsRapidDecayAtZeroAndInfinity (cvU μ κ fun t => rightFactorKernel x.1 t / ch x t) ∧ ∃ s, UnitsMellinTransform μ (cvU μ κ fun t => rightFactorKernel x.1 t / ch x t) (0, s) ≠ 0) ∧ IsRapidDecayAtZeroAndInfinity (cvU μ κ fun t => leftFactorKernel x.1 t / ch x t) ∧ ∃ s, UnitsMellinTransform μ (cvU μ κ fun t => leftFactorKernel x.1 t / ch x t) (0, s) ≠ 0
def LowerBlockFunctionalEquation : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (z : ℂ) (kL kR : 𝕜ˣ → ℂ) x ℓ', IsSelfDualMeasure μ → SmoothVectorSpace R 𝒱 𝔑 → IsParabolicEquivariantFunctional R 𝒱 𝔑 z x ℓ' → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR →
  (∀ v ∈ 𝒱, FEk μ (MonoidHom.id _) kL kR (TwistedWhittakerCoefficient R ℓ' z v)) → ∀ v ∈ 𝒱, FEk μ (MonoidHom.id _) (cvU μ kL fun t => rightFactorKernel x.1 t / ch x t) (cvU μ kR fun t => leftFactorKernel x.1 t / ch x t) (TwistedWhittakerCoefficient (R.comp blockOneEmbedding) ℓ' (z + 1 / 2) v)

end GeneralLinearForms.ArchimedeanModels
