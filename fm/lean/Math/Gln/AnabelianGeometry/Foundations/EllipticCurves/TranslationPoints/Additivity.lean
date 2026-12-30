import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem ultrametric_norm_add_eq_of_norm_lt {S : Type} [NormedField S] [IsUltrametricDist S] {a b : S} (h : ‖b‖ < ‖a‖) :
    ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem coords_neg {S : Type} [Field S] {la : S} {q : Pt la} {x y : S} (h : HasAffineCoordinates₂ q x y) : HasAffineCoordinates₂ (-q) x (-y) := by
  obtain ⟨hn, rfl⟩ := h
  obtain ⟨y', hc, hy'⟩ : ∃ y', HasAffineCoordinates₂ (-(WeierstrassCurve.Affine.Point.some x y hn)) x y' ∧ y' = -y :=
    ⟨_, ⟨_, WeierstrassCurve.Affine.Point.neg_some hn⟩, by simp [WeierstrassCurve.Affine.negY, LegendreAffineCurve]⟩
  rwa [hy'] at hc

theorem coords_add_chord {S : Type} [Field S] {la : S} {q₁ q₂ : Pt la} {x₁ y₁ x₂ y₂ : S} (h₁ : HasAffineCoordinates₂ q₁ x₁ y₁)
    (h₂ : HasAffineCoordinates₂ q₂ x₂ y₂) (hx : x₁ ≠ x₂) :
    HasAffineCoordinates₂ (q₁ + q₂) (((y₁ - y₂) / (x₁ - x₂)) ^ 2 + (1 + la) - x₁ - x₂)
      (-((y₁ - y₂) / (x₁ - x₂) * ((((y₁ - y₂) / (x₁ - x₂)) ^ 2 + (1 + la) - x₁ - x₂) - x₁) + y₁)) := by
  obtain ⟨hn₁, rfl⟩ := h₁
  obtain ⟨hn₂, rfl⟩ := h₂
  obtain ⟨X, Y, hc, hX, hY⟩ : ∃ X Y, HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x₁ y₁ hn₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ hn₂) X Y ∧
      X = ((y₁ - y₂) / (x₁ - x₂)) ^ 2 + (1 + la) - x₁ - x₂ ∧
      Y = -((y₁ - y₂) / (x₁ - x₂) * ((((y₁ - y₂) / (x₁ - x₂)) ^ 2 + (1 + la) - x₁ - x₂) - x₁) + y₁) :=
    ⟨_, _, ⟨_, WeierstrassCurve.Affine.Point.add_of_X_ne hx⟩,
      by simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx, LegendreAffineCurve]; ring,
      by simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hx, LegendreAffineCurve]; ring⟩
  subst hY; subst hX; exact hc

theorem nearPointDifferenceSize_holds : NearPointDifferenceSize := by
  intro S _ la hu htwo hla hla1 p₀ p₁ x₀ y₀ x₁ y₁ h0 h1 hx0 hy0 hxs hys hne
  have h2y : ‖2 * y₀‖ = 1 := by rw [norm_mul, htwo, hy0, one_mul]
  have hs : ‖y₁ + y₀‖ = 1 := by
    have e1 : y₁ + y₀ = 2 * y₀ + (y₁ - y₀) := by ring
    rw [e1, ultrametric_norm_add_eq_of_norm_lt (by rw [h2y]; exact hys), h2y]
  have hy1 : ‖y₁‖ ≤ 1 := by
    have e1 : y₁ = y₀ + (y₁ - y₀) := by ring
    rw [e1]; exact ultrametric_norm_add_le_of_le₁₁ hy0.le hys.le
  have hx1 : ‖x₁‖ ≤ 1 := by
    have e1 : x₁ = x₀ + (x₁ - x₀) := by ring
    rw [e1]; exact ultrametric_norm_add_le_of_le₁₁ hx0 hxs.le
  have hxne : x₁ ≠ x₀ := by
    intro heq
    have q0 := legendre_equation_of_coords h0
    have q1 := legendre_equation_of_coords h1
    have hm : (y₁ - y₀) * (y₁ + y₀) = 0 := by rw [heq] at q1; linear_combination q1 - q0
    have hne0 : y₁ + y₀ ≠ 0 := by intro h; rw [h, norm_zero] at hs; exact zero_ne_one hs
    have hyeq : y₁ = y₀ := by
      have h5 := (mul_eq_zero.mp hm).resolve_right hne0; linear_combination h5
    apply hne
    obtain ⟨hn0, rfl⟩ := h0
    obtain ⟨hn1, rfl⟩ := h1
    subst heq; subst hyeq; rfl
  have hn0 := coords_neg h0
  have hadd := coords_add_chord h1 hn0 hxne
  rw [← sub_eq_add_neg] at hadd
  refine ⟨_, _, hadd, ?_⟩
  set L := (y₁ - -y₀) / (x₁ - x₀) with hL
  have hd0 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hxne
  have hdpos : 0 < ‖x₁ - x₀‖ := norm_pos_iff.mpr hd0
  have hLn : ‖L‖ = ‖x₁ - x₀‖⁻¹ := by rw [hL, norm_div, sub_neg_eq_add, hs, one_div]
  have ht : 1 < ‖L‖ := by rw [hLn]; exact (one_lt_inv₀ hdpos).mpr hxs
  have hc : ‖(1 + la) - x₁ - x₀‖ ≤ 1 :=
    ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_add_le_of_le₁₁ norm_one.le hla.le) hx1) hx0
  have hX : ‖L ^ 2 + (1 + la) - x₁ - x₀‖ = ‖L‖ ^ 2 := by
    have e1 : L ^ 2 + (1 + la) - x₁ - x₀ = L ^ 2 + ((1 + la) - x₁ - x₀) := by ring
    rw [e1, ultrametric_norm_add_eq_of_norm_lt (by rw [norm_pow]; nlinarith), norm_pow]
  have hX1 : ‖(L ^ 2 + (1 + la) - x₁ - x₀) - x₁‖ = ‖L‖ ^ 2 := by
    rw [sub_eq_add_neg, ultrametric_norm_add_eq_of_norm_lt (by rw [hX, norm_neg]; nlinarith), hX]
  have hY : ‖-(L * ((L ^ 2 + (1 + la) - x₁ - x₀) - x₁) + y₁)‖ = ‖L‖ ^ 3 := by
    rw [norm_neg, ultrametric_norm_add_eq_of_norm_lt (by rw [norm_mul, hX1]; nlinarith), norm_mul, hX1]; ring
  rw [hX, hY]
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [hLn, norm_div, hs, div_one]
  field_simp

end PadicSections.G.LocalCurveModels
