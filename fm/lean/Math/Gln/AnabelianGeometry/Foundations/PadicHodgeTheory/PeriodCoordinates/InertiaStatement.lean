import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def ExistsInertiaMovingSecondOrder : Prop := ∀ (l : ℕ) [Fact l.Prime] (k₀ : FinitePadicSubfield l), ∃ σ : Au l, IsIsometryFixingField k₀ σ ∧ (∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) ∧
  ∃ c : ℂ_[l], IsAlgebraic ℚ_[l] c ∧ ‖c‖ < 1 ∧ σ (σ c) - 2 * σ c + c ≠ 0
end PadicSections.G.LocalCurveModels
