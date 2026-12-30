import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.FactoredVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def ExistsPreparedFactoredVector : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (f : Form k) (S : Finset (Pl k)) (a : Sys k) (v : AdelicBoundedContinuous k f.n) (c : ℤ) κ W,
  (c = 1 ∨ c = -1) → IsUnramifiedCharacterOff (1 : k) S → InCuspidalClass f v → (∀ u ∉ S, Sat u v (a u)) → IsSmoothVector₃ v → WhittakerFactorsAtInfinity A c v κ W → ∃ (η : (Ad k)ˣ →* ℂ) (M : (Ad k)ˣ) (v₁ : AdelicBoundedContinuous k f.n) (κ₁ : G k f.n → ℂ), IsChar η ∧ IsModulus₂ S M ∧ In η S a v₁ ∧ Lev Set.univ M v₁ ∧
    IsSmoothVector₃ v₁ ∧ WhittakerFactorsAtInfinity A c v₁ κ₁ W ∧ κ₁ 1 ≠ 0 ∧ ∀ u ∉ S, (a u).prod ≠ 0

end GeneralLinearForms.ArchimedeanParameters
