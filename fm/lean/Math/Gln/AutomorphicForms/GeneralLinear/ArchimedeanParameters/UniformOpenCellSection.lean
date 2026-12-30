import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.OpenCellSections
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def St_cc : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (δ : ℝ), 0 < δ → ∃ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, (∀ u : ({p : Fin n × Fin n // p.1 < p.2} → 𝕜), ∃ r : ℝ, 0 ≤ r ∧ f (wl n * nN u) = r) ∧ f (wl n * nN (0 : ({p : Fin n × Fin n // p.1 < p.2} → 𝕜))) ≠ 0 ∧
  (∀ u : ({p : Fin n × Fin n // p.1 < p.2} → 𝕜), f (wl n * nN u) ≠ 0 → ‖u‖ < δ) ∧ ∃ U ∈ 𝓝 (1 : GL (Fin n) 𝕜), ∃ K : Set ({p : Fin n × Fin n // p.1 < p.2} → 𝕜), IsCompact K ∧ ∀ η ∈ U, ∀ u ∉ K, f (wl n * nN u * η) = 0

end GeneralLinearForms.ArchimedeanParameters
