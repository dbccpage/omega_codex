import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.PointsNearOrigin.SteepChord
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section G1Qb
variable {S : Type} [NormedField S] [IsUltrametricDist S]

theorem sub_eq_zero_or_exists_co_norm_le {la : S} (h2 : ‖(2 : S)‖ = 1) (hla : ‖la‖ = 1) (hla1 : ‖la - 1‖ = 1) {δ : ℝ} (hδ1 : δ < 1)
    {p p' : Pt la} {x y x' y' : S} (hp : HasAffineCoordinates₂ p x y) (hp' : HasAffineCoordinates₂ p' x' y') (hx : ‖x‖ ≤ 1) (hdx : ‖x - x'‖ ≤ δ)
    (hdy : ‖y - y'‖ ≤ δ) : p - p' = 0 ∨ ∃ X Y, HasAffineCoordinates₂ (p - p') X Y ∧ 1 < ‖X‖ ∧ ‖X‖ ≤ δ * ‖Y‖ := by
  have ey := legendre_equation_of_coords hp
  have ey' := legendre_equation_of_coords hp'
  have hy := norm_y_le_one_of_norm_x_le_one hla hp hx
  have hx' : ‖x'‖ ≤ 1 := by
    rw [show x' = x + -(x - x') by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; linarith))
  have hy' : ‖y'‖ ≤ 1 := norm_y_le_one_of_norm_x_le_one hla hp' hx'
  have hxO : x ∈ ClosedUnitBallSubring₄ S := hx
  have hx'O : x' ∈ ClosedUnitBallSubring₄ S := hx'
  have hlO : la ∈ ClosedUnitBallSubring₄ S := hla.le
  have h20 : (2 : S) ≠ 0 := by intro h; rw [h, norm_zero] at h2; exact zero_ne_one h2
  by_cases hxx : x = x'
  · subst hxx
    have hm : (y - y') * (y + y') = 0 := by linear_combination ey - ey'
    by_cases hyy : y = y'
    · left; subst hyy; rw [point_eq_of_coords_eq₂ hp hp', sub_self]
    right
    have hy'e : y' = -y := by
      rcases mul_eq_zero.1 hm with h | h
      · exact absurd (sub_eq_zero.1 h) hyy
      · linear_combination h
    have hy0 : y ≠ 0 := fun h => hyy (by rw [hy'e, h, neg_zero])
    have hnp : p' = -p := point_eq_of_coords_eq₂ hp' (by rw [hy'e]; exact coords_neg hp)
    rw [hnp, sub_neg_eq_add]
    have hyδ : ‖y‖ ≤ δ := by
      rw [hy'e, sub_neg_eq_add, ← two_mul, norm_mul, h2, one_mul] at hdy; exact hdy
    have hyl : ‖y‖ < 1 := lt_of_le_of_lt hyδ hδ1
    have hF : ‖3 * x ^ 2 - 2 * (1 + la) * x + la‖ = 1 :=
      norm_cubic_derivative_eq_one hla hla1 hx (by rw [← ey, norm_pow]; nlinarith [norm_nonneg y])
    obtain ⟨hn, rfl⟩ := hp
    have hne : y ≠ (LegendreAffineCurve la).negY x y := by
      simp only [WeierstrassCurve.Affine.negY, LegendreAffineCurve]
      intro h
      apply hy0
      have h2y : 2 * y = 0 := by linear_combination h
      exact (mul_eq_zero.1 h2y).resolve_left h20
    obtain ⟨m, hmdef⟩ : ∃ m, m = (3 * x ^ 2 - 2 * (1 + la) * x + la) / (2 * y) := ⟨_, rfl⟩
    have hsl : (LegendreAffineCurve la).slope x x y y = m := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hne, hmdef]
      simp only [WeierstrassCurve.Affine.negY, LegendreAffineCurve]
      congr 1 <;> ring
    have hc : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x y hn + WeierstrassCurve.Affine.Point.some x y hn)
        ((LegendreAffineCurve la).addX x x m) ((LegendreAffineCurve la).addY x x y m) := by
      rw [← hsl]; exact ⟨_, WeierstrassCurve.Affine.Point.add_of_Y_ne hne⟩
    have hX : (LegendreAffineCurve la).addX x x m = m ^ 2 + (1 + la) - x - x := by
      simp only [WeierstrassCurve.Affine.addX, LegendreAffineCurve]; ring
    have hY : (LegendreAffineCurve la).addY x x y m = -(m * ((LegendreAffineCurve la).addX x x m - x) + y) := by
      simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, LegendreAffineCurve]; ring
    have hmn : ‖m‖ = 1 / ‖y‖ := by rw [hmdef, norm_div, hF, norm_mul, h2, one_mul]
    have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hm1 : 1 < ‖m‖ := by rw [hmn, lt_div_iff₀ hyp, one_mul]; exact hyl
    have hkey : 1 ≤ δ * ‖m‖ := by rw [hmn, mul_one_div, le_div_iff₀ hyp, one_mul]; exact hyδ
    exact ⟨_, _, hc, steepChord_point_near_origin hla hx hx hy hm1 hkey hX hY⟩
  · right
    have hc := coords_add_chord hp (coords_neg hp') hxx
    rw [← sub_eq_add_neg] at hc
    obtain ⟨m, hmdef⟩ : ∃ m, m = (y - -y') / (x - x') := ⟨_, rfl⟩
    rw [← hmdef] at hc
    have hd0 : x - x' ≠ 0 := sub_ne_zero.2 hxx
    have hdpos : 0 < ‖x - x'‖ := norm_pos_iff.2 hd0
    have hkey : 1 ≤ δ * ‖m‖ := by
      rcases hy.lt_or_eq with hyl | hy1
      · have hF : ‖3 * x ^ 2 - 2 * (1 + la) * x + la‖ = 1 :=
          norm_cubic_derivative_eq_one hla hla1 hx (by rw [← ey, norm_pow]; nlinarith [norm_nonneg y])
        have hg : (y + y') * (y - y') = (x - x') * (x ^ 2 + x * x' + x' ^ 2 - (1 + la) * (x + x') + la) := by
          linear_combination ey - ey'
        have hb : ‖(x' - x) * (x' + 2 * x - (1 + la))‖ < 1 := by
          have hb1 : ‖x' + 2 * x - (1 + la)‖ ≤ 1 := (show x' + 2 * x - (1 + la) ∈ ClosedUnitBallSubring₄ S by aesop)
          rw [norm_mul, norm_sub_rev]
          calc ‖x - x'‖ * ‖x' + 2 * x - (1 + la)‖ ≤ δ * 1 :=
                mul_le_mul hdx hb1 (norm_nonneg _) (le_trans (norm_nonneg _) hdx)
            _ < 1 := by rw [mul_one]; exact hδ1
        have hGn : ‖x ^ 2 + x * x' + x' ^ 2 - (1 + la) * (x + x') + la‖ = 1 := by
          rw [show x ^ 2 + x * x' + x' ^ 2 - (1 + la) * (x + x') + la =
            (3 * x ^ 2 - 2 * (1 + la) * x + la) + (x' - x) * (x' + 2 * x - (1 + la)) by ring,
            ultrametric_norm_add_eq_of_norm_lt (by rw [hF]; exact hb), hF]
        have hyy : y - y' ≠ 0 := by
          intro h
          rw [h, mul_zero] at hg
          rcases mul_eq_zero.1 hg.symm with h' | h'
          · exact hd0 h'
          · rw [h', norm_zero] at hGn; exact zero_ne_one hGn
        have hmG : m = (x ^ 2 + x * x' + x' ^ 2 - (1 + la) * (x + x') + la) / (y - y') := by
          rw [hmdef, sub_neg_eq_add, div_eq_div_iff hd0 hyy]; linear_combination hg
        rw [hmG, norm_div, hGn, mul_one_div, le_div_iff₀ (norm_pos_iff.2 hyy), one_mul]; exact hdy
      · have hyy : ‖y + y'‖ = 1 := by
          have h2y : ‖2 * y‖ = 1 := by rw [norm_mul, h2, hy1, one_mul]
          rw [show y + y' = 2 * y + -(y - y') by ring, ultrametric_norm_add_eq_of_norm_lt (by rw [norm_neg, h2y]; linarith), h2y]
        rw [hmdef, sub_neg_eq_add, norm_div, hyy, mul_one_div, le_div_iff₀ hdpos, one_mul]; exact hdx
    have hδ0 : 0 < δ := by
      by_contra h
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (norm_nonneg m)
      linarith
    have hm1 : 1 < ‖m‖ := by
      by_contra h
      have := mul_le_mul_of_nonneg_left (not_lt.1 h) hδ0.le
      linarith
    exact ⟨_, _, hc, steepChord_point_near_origin hla hx hx' hy hm1 hkey rfl rfl⟩

end G1Qb
end PadicSections.G.LocalCurveModels
