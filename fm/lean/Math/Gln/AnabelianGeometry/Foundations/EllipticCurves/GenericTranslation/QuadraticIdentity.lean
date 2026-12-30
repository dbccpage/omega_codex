import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GenericTranslation.IntegralPolynomials
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Additivity
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.NormBounds
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels

section F
variable {S : Type} [NormedField S] [IsUltrametricDist S]

theorem norm_legendre_factors_eq_one {la x y : S} (hy : y ^ 2 = x * (x - 1) * (x - la)) (hy1 : ‖y‖ = 1) (hx : ‖x‖ ≤ 1)
    (hla : ‖la‖ ≤ 1) : ‖x‖ = 1 ∧ ‖x - 1‖ = 1 ∧ ‖x - la‖ = 1 := by
  have h1 : ‖x - 1‖ ≤ 1 := ultrametric_norm_sub_le_of_le₈ hx norm_one.le
  have h2 : ‖x - la‖ ≤ 1 := ultrametric_norm_sub_le_of_le₈ hx hla
  have hp : ‖x‖ * ‖x - 1‖ * ‖x - la‖ = 1 := by rw [← norm_mul, ← norm_mul, ← hy, norm_pow, hy1, one_pow]
  have n0 := norm_nonneg x
  have n1 := norm_nonneg (x - 1)
  have n2 := norm_nonneg (x - la)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg n0 n1, mul_nonneg n1 n2, mul_nonneg n0 n2,
    mul_le_one₀ hx n1 h1, mul_le_one₀ h1 n2 h2, mul_le_one₀ hx n2 h2]

theorem norm_x_sub_point_le_one {la u v m n : S} (hla : ‖la‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hm : ‖m‖ ≤ 1)
    (hn : ‖n‖ ≤ 1) (hmu : ‖m - u‖ = 1) : ‖((n - -v) / (m - u)) ^ 2 + (1 + la) - m - u‖ ≤ 1 := by
  have hl : ‖(n - -v) / (m - u)‖ ≤ 1 := by
    rw [norm_div, hmu, div_one]; exact ultrametric_norm_sub_le_of_le₈ hn (by rwa [norm_neg])
  have hl2 : ‖((n - -v) / (m - u)) ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hl
  exact ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_add_le_of_le₁₁ hl2 (ultrametric_norm_add_le_of_le₁₁ norm_one.le hla)) hm) hu

theorem norm_x_sub_point_sub_eq_one {la u v m n c B : S} (h2 : ‖(2 : S)‖ = 1) (hmu : ‖m - u‖ = 1)
    (hn : n ^ 2 = m * (m - 1) * (m - la)) (hv2 : v ^ 2 = u * (u - 1) * (u - la))
    (hx : ‖((n - -v) / (m - u)) ^ 2 + (1 + la) - m - u‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hn1 : ‖n‖ ≤ 1) (hv1 : ‖v‖ ≤ 1)
    (hB : B = c * (m - u) ^ 2 - (u * m ^ 2 + (u ^ 2 - 2 * (1 + la) * u + la) * m + la * u))
    (hq : ‖B ^ 2 - 4 * v ^ 2 * (m * (m - 1) * (m - la))‖ = 1) :
    ‖((n - -v) / (m - u)) ^ 2 + (1 + la) - m - u - c‖ = 1 := by
  have hD0 : m - u ≠ 0 := fun h => by rw [h, norm_zero] at hmu; exact zero_ne_one hmu
  generalize hl : (n - -v) / (m - u) = l at hx ⊢
  have hl' : l * (m - u) = n + v := by rw [← hl, div_mul_cancel₀ _ hD0]; ring
  have E : (m - u) ^ 2 * (l ^ 2 + (1 + la) - m - u - c) = 2 * v * n - B := by
    rw [hB]; linear_combination (l * (m - u) + (n + v)) * hl' + hn + hv2
  have hq' : (B - 2 * v * n) * (B + 2 * v * n) = B ^ 2 - 4 * v ^ 2 * (m * (m - 1) * (m - la)) := by
    linear_combination (-4 * v ^ 2) * hn
  have hxc : ‖l ^ 2 + (1 + la) - m - u - c‖ ≤ 1 := ultrametric_norm_sub_le_of_le₈ hx hc
  have e1 : ‖B - 2 * v * n‖ = ‖l ^ 2 + (1 + la) - m - u - c‖ := by
    rw [show B - 2 * v * n = -((m - u) ^ 2 * (l ^ 2 + (1 + la) - m - u - c)) by rw [E]; ring, norm_neg, norm_mul,
      norm_pow, hmu, one_pow, one_mul]
  have hvn : ‖2 * v * n‖ ≤ 1 := by
    rw [norm_mul, norm_mul, h2, one_mul]; exact mul_le_one₀ hv1 (norm_nonneg _) hn1
  have e2 : ‖B + 2 * v * n‖ ≤ 1 := by
    rw [show B + 2 * v * n = (B - 2 * v * n) + 2 * (2 * v * n) by ring]
    exact ultrametric_norm_add_le_of_le₁₁ (by rw [e1]; exact hxc) (norm_mul_le_of_le_one_of_le₄ h2.le hvn)
  rw [← hq', norm_mul, e1] at hq
  nlinarith [norm_nonneg (B + 2 * v * n), norm_nonneg (l ^ 2 + (1 + la) - m - u - c)]

theorem exists_point_of_two_mul_ne_zero {la m n : S} (hn : n ^ 2 = m * (m - 1) * (m - la)) (hn0 : 2 * n ≠ 0) :
    ∃ P : Pt la, HasAffineCoordinates₂ P m n := by
  have h : (LegendreAffineCurve la).Nonsingular m n := by
    rw [WeierstrassCurve.Affine.nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [WeierstrassCurve.Affine.equation_iff]
      simp only [LegendreAffineCurve]
      linear_combination hn
    · simp only [LegendreAffineCurve]
      simpa using hn0
  exact ⟨WeierstrassCurve.Affine.Point.some m n h, h, rfl⟩
end F

end PadicSections.G.LocalCurveModels
