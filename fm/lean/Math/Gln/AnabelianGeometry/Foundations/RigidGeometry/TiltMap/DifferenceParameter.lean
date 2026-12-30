import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.LegendreEquation
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open WeierstrassCurve.Affine
section U0T
variable {L : Type} [Field L]

theorem legendre_negY (la x y : L) : (LegendreAffineCurve la).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, LegendreAffineCurve]

theorem pointParameter_some {la X Y : L} (h : (LegendreAffineCurve la).Nonsingular X Y) : tc (Point.some X Y h : Pt la) = -X / Y := by
  have hex : ∃ q : L × L, HasAffineCoordinates₂ (Point.some X Y h : Pt la) q.1 q.2 := ⟨(X, Y), h, rfl⟩
  unfold tc; rw [dif_pos hex]
  obtain ⟨h1, e1⟩ := hex.choose_spec
  simp only [Point.some.injEq] at e1
  rw [← e1.1, ← e1.2]

theorem legendre_some_sub_some_eq_chord {la x y x0 y0 : L} (h : (LegendreAffineCurve la).Nonsingular x y) (h0 : (LegendreAffineCurve la).Nonsingular x0 y0)
    (hne : ¬(x = x0 ∧ y = y0)) :
    ∃ h3, (Point.some x y h - Point.some x0 y0 h0 : Pt la) =
      Point.some ((LegendreAffineCurve la).addX x x0 ((LegendreAffineCurve la).slope x x0 y ((LegendreAffineCurve la).negY x0 y0)))
        ((LegendreAffineCurve la).addY x x0 y ((LegendreAffineCurve la).slope x x0 y ((LegendreAffineCurve la).negY x0 y0))) h3 := by
  have hxy : ¬(x = x0 ∧ y = (LegendreAffineCurve la).negY x0 ((LegendreAffineCurve la).negY x0 y0)) := by
    rw [legendre_negY, legendre_negY, neg_neg]; exact hne
  rw [sub_eq_add_neg, Point.neg_some, Point.add_some hxy]
  exact ⟨_, rfl⟩

theorem legendre_slope_mul_coord_sub {la x y x0 y0 : L} (h : (LegendreAffineCurve la).Nonsingular x y) (h0 : (LegendreAffineCurve la).Nonsingular x0 y0)
    (hne : ¬(x = x0 ∧ y = y0)) :
    (LegendreAffineCurve la).slope x x0 y ((LegendreAffineCurve la).negY x0 y0) * (x - x0) = y + y0 ∧
      (LegendreAffineCurve la).slope x x0 y ((LegendreAffineCurve la).negY x0 y0) * (y - y0) = x ^ 2 + x * x0 + x0 ^ 2 - (1 + la) * (x + x0) + la := by
  have e := LtL_E2_E.legendre_equation_of_nonsingular₂ h
  have e0 := LtL_E2_E.legendre_equation_of_nonsingular₂ h0
  by_cases hx : x = x0
  · subst hx
    have hy : y ≠ y0 := fun hy => hne ⟨rfl, hy⟩
    have hyy : y = -y0 := by
      have : (y - y0) * (y + y0) = 0 := by linear_combination e - e0
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd (sub_eq_zero.1 h1) hy
      · linear_combination h1
    have h2y : y - (LegendreAffineCurve la).negY x y ≠ 0 := by
      rw [legendre_negY]; intro h2; apply hy; linear_combination h2 - hyy
    have hne' : y ≠ (LegendreAffineCurve la).negY x ((LegendreAffineCurve la).negY x y0) := by rw [legendre_negY, legendre_negY, neg_neg]; exact hy
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne']
    refine ⟨by rw [sub_self, mul_zero, hyy, neg_add_cancel], ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff h2y, legendre_negY]
    simp only [LegendreAffineCurve]
    rw [hyy]; ring
  · have hd : x - x0 ≠ 0 := sub_ne_zero.2 hx
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx, legendre_negY, sub_neg_eq_add]
    refine ⟨by field_simp, ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff hd]
    linear_combination e - e0

theorem pointParameter_sub_eq_inverse_slope {la x y x0 y0 : L} (h : (LegendreAffineCurve la).Nonsingular x y) (h0 : (LegendreAffineCurve la).Nonsingular x0 y0)
    (hne : ¬(x = x0 ∧ y = y0)) {t : L} (ht : t * (LegendreAffineCurve la).slope x x0 y ((LegendreAffineCurve la).negY x0 y0) = 1)
    (hD : 1 + ((1 + la - x - x0) - x) * t ^ 2 + y * t ^ 3 ≠ 0) :
    tc (Point.some x y h - Point.some x0 y0 h0 : Pt la) =
      t * (1 + (1 + la - x - x0) * t ^ 2) / (1 + ((1 + la - x - x0) - x) * t ^ 2 + y * t ^ 3) := by
  obtain ⟨h3, e3⟩ := legendre_some_sub_some_eq_chord h h0 hne
  rw [e3, pointParameter_some]
  set ℓ := (LegendreAffineCurve la).slope x x0 y ((LegendreAffineCurve la).negY x0 y0) with hℓ
  have ht0 : t ≠ 0 := by rintro rfl; rw [zero_mul] at ht; exact zero_ne_one ht
  have hl : ℓ = t⁻¹ := eq_inv_of_mul_eq_one_right ht
  have hX : (LegendreAffineCurve la).addX x x0 ℓ = ℓ ^ 2 + (1 + la) - x - x0 := by
    simp [WeierstrassCurve.Affine.addX, LegendreAffineCurve]; ring
  have hY : (LegendreAffineCurve la).addY x x0 y ℓ = -(ℓ * ((ℓ ^ 2 + (1 + la) - x - x0) - x) + y) := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, legendre_negY, hX]
  rw [hX, hY, hl]
  have hD' : t ^ 3 * (t⁻¹ * ((t⁻¹) ^ 2 + (1 + la) - x - x0 - x) + y) = 1 + ((1 + la - x - x0) - x) * t ^ 2 + y * t ^ 3 := by
    field_simp; ring
  have hD'' : t⁻¹ * ((t⁻¹) ^ 2 + (1 + la) - x - x0 - x) + y ≠ 0 := by
    intro h0'; apply hD; rw [← hD', h0', mul_zero]
  rw [neg_div_neg_eq, div_eq_div_iff hD'' hD]
  field_simp
  ring
end U0T
end PadicSections.G.LocalCurveModels
