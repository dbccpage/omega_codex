import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.ApproximatePower
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.ParameterUniqueness
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open WeierstrassCurve.Affine

theorem chordParameter_eq_of_slope {F : Type} [Field F] {lam x₀ y₀ x₁ y₁ α : F} (hα : α = (x₁ - x₀) / (y₁ + y₀)) (hx : x₁ ≠ x₀)
    (hB : y₁ + y₀ ≠ 0) (hden : 1 + α ^ 2 * (1 + lam - 2 * x₁ - x₀) + y₁ * α ^ 3 ≠ 0) :
    -(((y₁ + y₀) / (x₁ - x₀)) ^ 2 + (1 + lam) - x₁ - x₀) /
      (-(((y₁ + y₀) / (x₁ - x₀)) * ((((y₁ + y₀) / (x₁ - x₀)) ^ 2 + (1 + lam) - x₁ - x₀) - x₁) + y₁)) =
    α * (1 + (1 + lam - x₁ - x₀) * α ^ 2) / (1 + α ^ 2 * (1 + lam - 2 * x₁ - x₀) + y₁ * α ^ 3) := by
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.2 hx
  have hα0 : α ≠ 0 := by rw [hα]; exact div_ne_zero hx' hB
  have hL : (y₁ + y₀) / (x₁ - x₀) = α⁻¹ := by rw [hα, inv_div]
  rw [hL]
  have hY : -(α⁻¹ * ((α⁻¹) ^ 2 + (1 + lam) - x₁ - x₀ - x₁) + y₁) = -(1 + α ^ 2 * (1 + lam - 2 * x₁ - x₀) + y₁ * α ^ 3) / α ^ 3 := by
    field_simp
    ring
  rw [hY]
  field_simp
  ring

section S
variable {l : ℕ} [Fact l.Prime] {la : ℂ_[l]}

theorem two_torsion_not_mem_nearOriginSubgroup₂ (hD : ∀ δ < (1 : ℝ), ∀ (p p' : Pt la) x y x' y', HasAffineCoordinates₂ p x y → HasAffineCoordinates₂ p' x' y' → ‖x‖ ≤ 1 → 0 ≤ δ →
      (p - p' ∈ NearOriginSubgroup la δ ↔ ‖x - x'‖ ≤ δ ∧ ‖y - y'‖ ≤ δ))
    {e₁ e₂ : ℂ_[l]} (h12 : e₁ ≠ e₂) (he1 : ‖e₁‖ ≤ 1) (hd : ‖e₁ - e₂‖ = 1) {P₁ P₂ T : Pt la} (hP1 : HasAffineCoordinates₂ P₁ e₁ 0)
    (hP2 : HasAffineCoordinates₂ P₂ e₂ 0) (hT : HasAffineCoordinates₂ T (1 + la - e₁ - e₂) 0) {δ : ℝ} (hδ : δ < 1) (hδ0 : 0 ≤ δ) : T ∉ NearOriginSubgroup la δ := by
  have hc := coords_sub_chord hP1 hP2 h12
  have hc' : HasAffineCoordinates₂ (P₁ - P₂) (1 + la - e₁ - e₂) 0 := coords_congr hc (by first | (simp; done) | (simp; ring)) (by simp)
  have hTe : T = P₁ - P₂ := point_eq_of_coords_eq₂ hT hc'
  intro hTm
  rw [hTe] at hTm
  have h3 := ((hD δ hδ P₁ P₂ e₁ 0 e₂ 0 hP1 hP2 he1 hδ0).1 hTm).1
  linarith
end S

end PadicSections.G.LocalCurveModels
