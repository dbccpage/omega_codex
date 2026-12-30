import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.InductiveStep

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def WhittakerModerateGrowth₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜), IsSelfDualMeasure μ → IsLam (n := n) μ c (lam μ c) → ∀ (L : List CharacterEntry) (R : ℝ), ∃ (N r : ℕ) (A : ℝ), ∀ z : Fin n → ℂ, ‖z‖ ≤ R → ∀ f ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L z), ∀ B, PBk N f B →
  ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → ‖Wf μ c (auxiliaryItem₄ L z) f g‖ ≤ A * B * C ^ r
def WhittakerContinuousEquivariant : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜), IsSelfDualMeasure μ → IsLam (n := n) μ c (lam μ c) → ∀ L : List CharacterEntry, ∀ f ∈ NormalisedPrincipalSeries (n := n) L, Continuous (Wf μ c L f) ∧
  ∀ y g : GL (Fin n) 𝕜, Uni y → Wf μ c L f (y * g) = ek (c * sup 0 y) * Wf μ c L f g
def WhittakerGaugeEstimate₂ : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜), IsSelfDualMeasure μ → c ≠ 0 → IsLam (n := n) μ c (lam μ c) → ∀ (L : List CharacterEntry) (R : ℝ), ∃ (r : ℕ) (M K : ℕ → ℕ) (A : ℕ → ℝ), ∀ z : Fin n → ℂ, ‖z‖ ≤ R →
    ∀ f ∈ NormalisedPrincipalSeries (auxiliaryItem₄ L z), ∀ B : ℕ → ℝ, (∀ N, PBk (K N) f (B N)) → ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g →
      HasGaugeBound r (fun N => A N * B N * C ^ M N) fun x => Wf μ c (auxiliaryItem₄ L z) f (x * g)

end GeneralLinearForms.JacquetFunctionals
