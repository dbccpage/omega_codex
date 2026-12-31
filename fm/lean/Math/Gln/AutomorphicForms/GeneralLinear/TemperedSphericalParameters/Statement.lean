import Gln.AutomorphicForms.GeneralLinear.Background.SphericalTemperedParameters
import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanLocal
import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.TemperedSphericalParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

def St_int : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (c : GL (Fin n) 𝕜 → ℂ) (σ R : ℝ), IsBiInvariantHaarMeasure ν → Continuous c → 0 < σ → (∀ z x, ‖c (blockScalarDiagonal n z * x)‖ = ‖c x‖) →
  (∀ μ : Measure (GeneralLinearGroup.det : GL (Fin n) 𝕜 →* 𝕜ˣ).ker, μ.IsHaarMeasure → ∀ p : ℝ, 2 < p → MemLp (fun h => c h.1) (ENNReal.ofReal p) μ) →
  IntegrableOn (fun x => ‖c x‖ * ‖x.val.det‖ ^ (ArchimedeanWhittaker.dd 𝕜 * (σ + (n - 1) / 2))) {x | (∀ a b, ‖x.val a b‖ ≤ R) ∧ (ArchimedeanWhittaker.dd 𝕜 = 1 → 0 < RCLike.re x.val.det)} ν
def St_loc : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (ν : Measure (GL (Fin n) 𝕜)) (c : GL (Fin n) 𝕜 → ℂ) (l : Multiset ℂ), IsBiInvariantHaarMeasure ν → Continuous c → c 1 ≠ 0 → SphericalVectors.FxK (MonoidHom.id _) c →
  (∀ z, ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ x, c (blockScalarDiagonal n z * x) = w * c x) → WkI ν (MonoidHom.id _) l c →
  (∀ μ : Measure (GeneralLinearGroup.det : GL (Fin n) 𝕜 →* 𝕜ˣ).ker, μ.IsHaarMeasure → ∀ p : ℝ, 2 < p → MemLp (fun h => c h.1) (ENNReal.ofReal p) μ) → ∀ z ∈ l, 0 ≤ z.re
def TemperedSphericalParametersGlobal : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) (f g : Form k) v₀ l, P.Inf → InCuspidalClass f v₀ → SphericalVectors.FxK P.j v₀ → IsTemperedAtPlace P.j f.φ → Same f g → InfAt P.j g.φ l → ∀ z ∈ l, 0 ≤ z.re
def SphericalParametersImaginary : Prop := LastSphT

end GeneralLinearForms.TemperedSphericalParameters
