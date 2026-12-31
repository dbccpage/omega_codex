import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.OpenCellSections
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BruhatCellSections
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker

def FactoredVectorUnramifiedParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (c : ℤ) (v : AdelicBoundedContinuous k n) κ W (hv : FV A c v κ W),
  InCuspidalClass ⟨n, hv.pos, v, hv.cusp⟩ v ∧ ∃ (S : Finset (Pl k)) (a : Sys k), WhittakerRays.IsUnramifiedCharacterOff (1 : k) S ∧ (∀ u ∉ S, Sat u v (a u)) ∧ satakeSystemTheory.Cusp S a
def St_unC : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (n : ℕ) (c : ℤ) (v : AdelicBoundedContinuous k n) κ W, FV A c v κ W →
  (∀ i, ∃ g, W i g ≠ 0) → ∀ i (z : 𝕜ˣ) g, ‖W i (blockScalarDiagonal n z * g)‖ = ‖W i g‖
def WhittakerSquareIntegralPositive : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)), NuK ν → ∀ (W : GL (Fin n) 𝕜 → ℂ) (Φ : (Fin n → 𝕜) → ℝ) (x : ℝ),
  0 < n → Continuous W → (∀ u g, Uni u → ‖W (u * g)‖ = ‖W g‖) → (∀ (z : 𝕜ˣ) g, ‖W (blockScalarDiagonal n z * g)‖ = ‖W g‖) → (∃ g, W g ≠ 0) → Continuous Φ → (∀ y, 1 ≤ ‖y‖ → ‖y‖ ≤ 2 → 1 ≤ Φ y) → (∀ y, 0 ≤ Φ y) →
  0 < ∫⁻ p : GL (Fin n) 𝕜 × (Fin n → 𝕜), ‖inI (fun g => ((‖W g‖ ^ 2 * Φ (ArchimedeanWhittaker.lastRow₃ g) : ℝ) : ℂ) * mp g.val.det x) p.1 p.2‖ₑ ∂(ν.prod (Measure.pi fun _ => μ))
def SmoothAnnulusBumpExists : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), ∃ Φ : (Fin n → 𝕜) → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ Φ 0 = 0 ∧ (∀ y, 0 ≤ Φ y) ∧ ∀ y, 1 ≤ ‖y‖ → ‖y‖ ≤ 2 → 1 ≤ Φ y

end GeneralLinearForms.ArchimedeanParameters
