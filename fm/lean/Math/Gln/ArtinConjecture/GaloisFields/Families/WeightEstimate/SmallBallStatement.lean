import Gln.ArtinConjecture.GaloisFields.Parts.Part10
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW

def HaarSmall : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ∀ (n : ℕ) (sp : Prop) (m : ℕ), 1 ≤ n → 1 ≤ m →
  ∀ μ : Measure (grp n sp), IsProbabilityMeasure μ → μ.IsMulLeftInvariant → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ (α β w : ℂ), (1 ≤ ‖α‖ ∨ 1 ≤ ‖β‖) → (¬ sp → β = 0) →
      μ {g | ‖α * (g.val.val ^ m).trace + β * conj ((g.val.val ^ m).trace) - w‖ ≤ δ} ≤ ENNReal.ofReal η


def HaarSmallW : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → ∀ (c : Consts) (B : Base) (W : TowerWithFamilies B), 3 ≤ W.N → W.Ax c →
  ∀ (s : Finset B.P) (b : B.P → ℂ), (∀ p ∈ s, Places.pl p ∉ W.S) → (∀ p ∈ s, ∀ p' ∈ s, Places.nm p = Places.nm p') →
  (∃ p ∈ s, b p ≠ 0) → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ (i : W.Fam) (z : ℂ),
    W.μK {g | ‖∑ p ∈ s, b p * W.tracePowerAtPrime i p g - z‖ ≤ δ} ≤ ENNReal.ofReal η

end ArtinGaloisProofs.TraceWeightEstimate
