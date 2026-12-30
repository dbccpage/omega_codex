import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.PointActionStatement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def TiltOfIsometryIsRingHom : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ B : Type) [Field Ω] [Field κ] [NormedField B] [Algebra κ B]
    (b : ConstantFieldWithResidueMap l Ω κ) (ρ : ℝ) (sh : B → ℂ_[l]) (fl : ℂ_[l] → B), NormedTilt b ρ B sh fl → CharP B l → (l : ℝ)⁻¹ ≤ ρ → ρ < 1 →
  ∀ σ : Au l, (∀ z, ‖σ z‖ = ‖z‖) → ∃ T : B →+* B, (∀ x, ‖T x‖ = ‖x‖) ∧
    ∀ x, ‖x‖ ≤ 1 → ‖T x - fl (σ (sh x))‖ ≤ ρ

end PadicSections.G.LocalCurveModels
