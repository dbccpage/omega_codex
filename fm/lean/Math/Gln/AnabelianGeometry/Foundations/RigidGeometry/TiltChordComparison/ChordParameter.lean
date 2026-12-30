import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.ChordFunction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section MV
variable {S₀ S₁ : Type} [NormedField S₀] [IsUltrametricDist S₀] [NormedField S₁] [IsUltrametricDist S₁] {s : S₀ → S₁} {ρ : ℝ}

theorem approximateImage_chordParameter (hs : IsApproximateHom s ρ) (hρ1 : ρ < 1) {la α x₀ x₁ y₁ : S₀} {la' α' x₀' x₁' y₁' : S₁}
    (hla : IsNearImage s ρ la la') (hα : IsNearImage s ρ α α') (h0 : IsNearImage s ρ x₀ x₀')
    (h1 : IsNearImage s ρ x₁ x₁') (hy : IsNearImage s ρ y₁ y₁') (hα1 : ‖α‖ < 1) (hα1' : ‖α'‖ < 1) :
    IsNearImage s ρ (ChordParameterOfSlope la α x₀ x₁ y₁) (ChordParameterOfSlope la' α' x₀' x₁' y₁') := by
  have c1 : IsNearImage s ρ (1 : S₀) 1 := ⟨by simp, by simp, by rw [norm_sub_rev]; exact hs.1⟩
  have hc := approximateImage_sub hs (approximateImage_sub hs (isNearImage_add hs c1 hla) h1) h0
  have hc2 : IsNearImage s ρ (1 + la - 2 * x₁ - x₀) (1 + la' - 2 * x₁' - x₀') := by
    rw [show 1 + la - 2 * x₁ - x₀ = 1 + la - x₁ - x₁ - x₀ by ring, show 1 + la' - 2 * x₁' - x₀' = 1 + la' - x₁' - x₁' - x₀' by ring]
    exact approximateImage_sub hs (approximateImage_sub hs (approximateImage_sub hs (isNearImage_add hs c1 hla) h1) h1) h0
  have hα2 : IsNearImage s ρ (α ^ 2) (α' ^ 2) := by rw [sq, sq]; exact approximateImage_mul hs hρ1.le hα hα
  have hα3 : IsNearImage s ρ (α ^ 3) (α' ^ 3) := by
    rw [show α ^ 3 = α ^ 2 * α by ring, show α' ^ 3 = α' ^ 2 * α' by ring]; exact approximateImage_mul hs hρ1.le hα2 hα
  have hN := isNearImage_add hs c1 (approximateImage_mul hs hρ1.le hc hα2)
  have hDn := isNearImage_add hs (isNearImage_add hs c1 (approximateImage_mul hs hρ1.le hα2 hc2)) (approximateImage_mul hs hρ1.le hy hα3)
  unfold ChordParameterOfSlope
  exact approximateImage_div hs hρ1 (approximateImage_mul hs hρ1.le hα hN) hDn (norm_one_add_sq_add_cube_eq_one hc2.1 hy.1 hα1)
    (norm_one_add_sq_add_cube_eq_one hc2.2.1 hy.2.1 hα1')
end MV

end PadicSections.G.LocalCurveModels
