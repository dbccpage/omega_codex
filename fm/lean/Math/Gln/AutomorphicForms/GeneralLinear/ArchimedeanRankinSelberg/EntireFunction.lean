import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.WeakIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

open GeneralLinearForms.JacquetFunctionals

def ExistsGaussianMellinKernel : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∃ (k : 𝕜ˣ → ℂ) (c : ℂ), IsRapidDecayAtZeroAndInfinity k ∧ c ≠ 0 ∧ ∀ (r : ℕ) (s : ℂ), UnitsMellinTransform μ (cvF μ (List.ofFn fun _ : Fin (r + 1) => k)) (0, s) = (c * exp (s ^ 2 / 4)) ^ (r + 1)
def PhragmenLindelofGaussianGrowth : Prop := ∀ (E : ℂ → ℂ) (a b M C c : ℝ), Differentiable ℂ E → a ≤ b → (∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C * Real.exp (c * s.im ^ 2)) →
  (∀ s : ℂ, s.re = a ∨ s.re = b → ‖E s‖ ≤ M) → ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ M
def WeakIdentityEntireFunction : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (kL kR : 𝕜ˣ → ℂ) (e : ℂ),
  IsWhittakerTypeWithGauges 1 W → IsWhittakerTypeWithGauges (-1) W' → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR → WeakRankinSelbergIdentity₂ μ ν hr.le W W' kL kR e → ∃ (E : ℂ → ℂ) (σ : ℝ), IsEntireBoundedInStrips E ∧ ∀ s : ℂ, σ < s.re →
    INi μ ν (archZetaIntegrand hr.le W W' s) ∧ ze μ ν hr.le W W' s * UnitsMellinTransform μ kL (0, s) = E s ∧ (∀ x, Integrable (fun Y => W (sg n ^ r * hY x Y)) (muM μ r (n - r - 1))) ∧
    INi μ ν (archDualZetaIntegrand μ W W' (-s)) ∧ zd μ ν W W' (-s) * e * UnitsMellinTransform μ kR (0, -s) = E (-s)
def ZetaIntegralsHolomorphicFarOut : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (n r : ℕ) (hr : r < n) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ), IsWhittakerTypeWithGauges 1 W → IsWhittakerTypeWithGauges (-1) W' → ∃ σ : ℝ,
  (∀ y z, DifferentiableOn ℂ (ze μ ν hr.le (fun g => W (g * y)) fun h => W' (h * z)) {s | σ < s.re} ∧ DifferentiableOn ℂ (zd μ ν (fun g => W (g * y)) fun h => W' (h * z)) {s | s.re < -σ}) ∧
  (∀ y z (s : ℂ), (σ < s.re → INi μ ν (archZetaIntegrand hr.le (fun g => W (g * y)) (fun h => W' (h * z)) s)) ∧
    (s.re < -σ → (∀ x, Integrable (fun Y => W (sg n ^ r * hY x Y * y)) (muM μ r (n - r - 1))) ∧ INi μ ν (archDualZetaIntegrand μ (fun g => W (g * y)) (fun h => W' (h * z)) s))) ∧
  (∀ a b R : ℝ, σ < a → ∃ C, ∀ y z (s : ℂ), HasEntriesBoundedBy R y → HasEntriesBoundedBy R z → a ≤ s.re → s.re ≤ b → ‖ze μ ν hr.le (fun g => W (g * y)) (fun h => W' (h * z)) s‖ ≤ C ∧
    ‖zd μ ν (fun g => W (g * y)) (fun h => W' (h * z)) (-s)‖ ≤ C) ∧
  ∀ (a : ℝ) y₀ z₀, σ < a → ∀ δ > 0, ∀ᶠ p : GL (Fin n) 𝕜 × GL (Fin r) 𝕜 in 𝓝 (y₀, z₀), ∀ s : ℂ, s.re = a →
    ‖ze μ ν hr.le (fun g => W (g * p.1)) (fun h => W' (h * p.2)) s - ze μ ν hr.le (fun g => W (g * y₀)) (fun h => W' (h * z₀)) s‖ ≤ δ ∧
    ‖zd μ ν (fun g => W (g * p.1)) (fun h => W' (h * p.2)) (-s) - zd μ ν (fun g => W (g * y₀)) (fun h => W' (h * z₀)) (-s)‖ ≤ δ

end GeneralLinearForms.ArchimedeanRankinSelberg
