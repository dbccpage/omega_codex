import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.HeightTwoPeriods
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory
def InertiaFixedNormMemBase : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (y : ℂ_[l]), (∀ σ : Au l, IsInertiaElement₄ k σ → σ y = y) →
  ∃ a ∈ k.1, ‖y‖ = ‖a‖
end PadicSections.G.LocalCurveModels
