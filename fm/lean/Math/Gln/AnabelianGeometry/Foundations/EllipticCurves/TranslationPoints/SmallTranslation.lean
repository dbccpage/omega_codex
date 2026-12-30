import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Additivity
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem norm_y_sq_eq_norm_x_cube {S : Type} [NormedField S] [IsUltrametricDist S] {la : S} (hla : ‖la‖ = 1)
    {p : Pt la} {x y : S} (h : HasAffineCoordinates₂ p x y) (hx : 1 < ‖x‖) : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
  have he := legendre_equation_of_coords h
  have h1 : ‖x - 1‖ = ‖x‖ := by rw [sub_eq_add_neg, ultrametric_norm_add_eq_of_norm_lt (by rw [norm_neg, norm_one]; exact hx)]
  have h2 : ‖x - la‖ = ‖x‖ := by rw [sub_eq_add_neg, ultrametric_norm_add_eq_of_norm_lt (by rw [norm_neg, hla]; exact hx)]
  rw [← norm_pow, he, norm_mul, norm_mul, h1, h2]; ring

theorem exists_coords_add_near_of_one_lt_norm {S : Type} [NormedField S] [IsUltrametricDist S] {la : S} (htwo : ‖(2 : S)‖ = 1)
    (hla : ‖la‖ = 1) {q g : Pt la} {a b u v : S} (hq : HasAffineCoordinates₂ q a b) (hg : HasAffineCoordinates₂ g u v) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ = 1)
    (hu : 1 < ‖u‖) : ∃ a₁ b₁, HasAffineCoordinates₂ (q + g) a₁ b₁ ∧ ‖a₁ - a‖ < 1 ∧ ‖b₁ - b‖ < 1 := by
  have hne : a ≠ u := by intro h; rw [h] at ha; linarith
  have hadd := coords_add_chord hq hg hne
  refine ⟨_, _, hadd, ?_⟩
  set L := (b - v) / (a - u) with hLdef
  have hveq := legendre_equation_of_coords hg
  have hts : ‖v‖ ^ 2 = ‖u‖ ^ 3 := norm_y_sq_eq_norm_x_cube hla hg hu
  have ht0 : 0 ≤ ‖v‖ := norm_nonneg _
  have hs0 : 0 < ‖u‖ := by linarith
  have hst : ‖u‖ ≤ ‖v‖ := by
    by_contra hc'
    have hc := lt_of_not_ge hc'
    nlinarith [mul_lt_mul'' hc hc ht0 ht0]
  have hts2 : ‖v‖ < ‖u‖ ^ 2 := by
    by_contra hc'
    have hc := le_of_not_gt hc'
    nlinarith [mul_le_mul hc hc (sq_nonneg ‖u‖) ht0]
  have ht1 : 1 ≤ ‖v‖ := by linarith
  have hau : ‖a - u‖ = ‖u‖ := by
    have e0 : a - u = -u + a := by ring
    rw [e0, ultrametric_norm_add_eq_of_norm_lt (by rw [norm_neg]; linarith), norm_neg]
  have hau0 : a - u ≠ 0 := by intro h; rw [h, norm_zero] at hau; linarith
  have hL : L * (a - u) = b - v := div_mul_cancel₀ _ hau0
  have m1 : ∀ {p q : S}, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → ‖p * q‖ ≤ 1 := fun hp hq => norm_mul_le_of_le_one_of_le₄ hp hq
  have a2 : ‖a * a‖ ≤ 1 := m1 ha ha
  have a3 : ‖a * a + a * a + a * a‖ ≤ 1 := ultrametric_norm_add_le_of_le₁₁ (ultrametric_norm_add_le_of_le₁₁ a2 a2) a2
  have hb1 : ‖b‖ ≤ 1 := hb.le
  have h1la : ‖1 + la‖ ≤ 1 := ultrametric_norm_add_le_of_le₁₁ norm_one.le hla.le
  have h2b : ‖2 * b‖ ≤ 1 := by rw [norm_mul, htwo, hb, one_mul]
  have hfa1 : ‖a * a + a * a + a * a - (1 + la) * a - (1 + la) * a + la‖ ≤ 1 :=
    ultrametric_norm_add_le_of_le₁₁ (ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ a3 (m1 h1la ha)) (m1 h1la ha)) hla.le
  have hb2 : ‖b ^ 2‖ ≤ 1 := by rw [norm_pow, hb, one_pow]
  have ha2 : ‖a ^ 2‖ ≤ 1 := by rw [pow_two]; exact a2
  have ha3 : ‖a ^ 3‖ ≤ 1 := by rw [pow_succ]; exact m1 ha2 ha
  have hc01 : ‖b ^ 2 + (1 + la - a - a) * a ^ 2‖ ≤ 1 :=
    ultrametric_norm_add_le_of_le₁₁ hb2 (m1 (ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ h1la ha) ha) ha2)
  have e1 : (L ^ 2 + (1 + la) - a - u - a) * (a - u) ^ 2 =
      (a * a + a * a + a * a - (1 + la) * a - (1 + la) * a + la) * u - 2 * b * v + (b ^ 2 + (1 + la - a - a) * a ^ 2) := by
    calc (L ^ 2 + (1 + la) - a - u - a) * (a - u) ^ 2 = (L * (a - u)) ^ 2 + (1 + la - a - a - u) * (a - u) ^ 2 := by ring
      _ = (b - v) ^ 2 + (1 + la - a - a - u) * (a - u) ^ 2 := by rw [hL]
      _ = _ := by linear_combination hveq
  have hNn : ‖(a * a + a * a + a * a - (1 + la) * a - (1 + la) * a + la) * u - 2 * b * v +
      (b ^ 2 + (1 + la - a - a) * a ^ 2)‖ ≤ ‖v‖ :=
    ultrametric_norm_add_le_of_le₁₁ (ultrametric_norm_sub_le_of_le₈ ((norm_mul_le_of_le_one_of_le₄ hfa1 le_rfl).trans hst) (norm_mul_le_of_le_one_of_le₄ h2b le_rfl))
      (hc01.trans ht1)
  constructor
  · have h5 : ‖L ^ 2 + (1 + la) - a - u - a‖ * ‖u‖ ^ 2 ≤ ‖v‖ := by
      rw [← hau, ← norm_pow, ← norm_mul, e1]; exact hNn
    have h6 := norm_nonneg (L ^ 2 + (1 + la) - a - u - a)
    nlinarith
  · have e2 : (-(L * (L ^ 2 + (1 + la) - a - u - a) + b) - b) * (a - u) ^ 3 =
        -(2 * b * (a + a + a - 1 - la) * u ^ 2 - (a * a + a * a + a * a - (1 + la) * a - (1 + la) * a + la) * (u * v) -
          (2 * b ^ 2 + (b ^ 2 + (1 + la - a - a) * a ^ 2)) * v +
          (b * (a * a + a * a + a * a - (1 + la) * a - (1 + la) * a + la) + 2 * b * la - (a * a + a * a + a * a) * b -
            (a * a + a * a + a * a) * b) * u +
          (b * (b ^ 2 + (1 + la - a - a) * a ^ 2) + 2 * b * a ^ 3)) := by
      calc (-(L * (L ^ 2 + (1 + la) - a - u - a) + b) - b) * (a - u) ^ 3 =
          -((L * (a - u)) * ((L ^ 2 + (1 + la) - a - u - a) * (a - u) ^ 2)) - 2 * b * (a - u) ^ 3 := by ring
        _ = -((b - v) * ((a * a + a * a + a * a - (1 + la) * a - (1 + la) * a + la) * u - 2 * b * v +
            (b ^ 2 + (1 + la - a - a) * a ^ 2))) - 2 * b * (a - u) ^ 3 := by rw [hL, e1]
        _ = _ := by linear_combination (-2 * b) * hveq
    have huv : ‖u‖ ≤ ‖u‖ * ‖v‖ := by nlinarith
    have hvv : ‖v‖ ≤ ‖u‖ * ‖v‖ := by nlinarith
    have h1v : (1 : ℝ) ≤ ‖u‖ * ‖v‖ := by nlinarith
    have hc1 : ‖2 * b * (a + a + a - 1 - la)‖ ≤ 1 :=
      m1 h2b (ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_add_le_of_le₁₁ (ultrametric_norm_add_le_of_le₁₁ ha ha) ha) norm_one.le) hla.le)
    have hA1 : ‖2 * b * (a + a + a - 1 - la) * u ^ 2‖ ≤ ‖u‖ * ‖v‖ :=
      norm_mul_le_of_le_one_of_le₄ hc1 (by rw [norm_pow]; nlinarith)
    have hA2 : ‖(a * a + a * a + a * a - (1 + la) * a - (1 + la) * a + la) * (u * v)‖ ≤ ‖u‖ * ‖v‖ :=
      norm_mul_le_of_le_one_of_le₄ hfa1 (norm_mul_le _ _)
    have hc3 : ‖2 * b ^ 2 + (b ^ 2 + (1 + la - a - a) * a ^ 2)‖ ≤ 1 := ultrametric_norm_add_le_of_le₁₁ (m1 htwo.le hb2) hc01
    have hA3 : ‖(2 * b ^ 2 + (b ^ 2 + (1 + la - a - a) * a ^ 2)) * v‖ ≤ ‖u‖ * ‖v‖ := norm_mul_le_of_le_one_of_le₄ hc3 hvv
    have hc4 : ‖b * (a * a + a * a + a * a - (1 + la) * a - (1 + la) * a + la) + 2 * b * la - (a * a + a * a + a * a) * b -
        (a * a + a * a + a * a) * b‖ ≤ 1 :=
      ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_add_le_of_le₁₁ (m1 hb1 hfa1) (m1 h2b hla.le)) (m1 a3 hb1)) (m1 a3 hb1)
    have hA4 := norm_mul_le_of_le_one_of_le₄ (b := u) hc4 huv
    have hA5 : ‖b * (b ^ 2 + (1 + la - a - a) * a ^ 2) + 2 * b * a ^ 3‖ ≤ ‖u‖ * ‖v‖ :=
      (ultrametric_norm_add_le_of_le₁₁ (m1 hb1 hc01) (m1 h2b ha3)).trans h1v
    have hM := ultrametric_norm_add_le_of_le₁₁ (ultrametric_norm_add_le_of_le₁₁ (ultrametric_norm_sub_le_of_le₈ (ultrametric_norm_sub_le_of_le₈ hA1 hA2) hA3) hA4) hA5
    have h7 : ‖-(L * (L ^ 2 + (1 + la) - a - u - a) + b) - b‖ * ‖a - u‖ ^ 3 ≤ ‖u‖ * ‖v‖ :=
      (by rw [norm_mul, norm_pow] : ‖-(L * (L ^ 2 + (1 + la) - a - u - a) + b) - b‖ * ‖a - u‖ ^ 3 =
        ‖(-(L * (L ^ 2 + (1 + la) - a - u - a) + b) - b) * (a - u) ^ 3‖).trans_le (by rw [e2, norm_neg]; exact hM)
    rw [hau] at h7
    by_contra hc'
    have hc := le_of_not_gt hc'
    nlinarith [mul_le_mul_of_nonneg_right hc (pow_pos hs0 3).le, mul_pos hs0 (sub_pos.mpr hts2)]

theorem smallTranslationBound_holds : SmallTranslationBound := by
  intro S _ la hu htwo hla hla1 p₀ x₀ y₀ h0 hx0 hy0 p hp
  suffices hM : ∀ q a b, HasAffineCoordinates₂ q a b → ‖a‖ ≤ 1 → ‖b‖ = 1 → ∃ a₁ b₁, HasAffineCoordinates₂ (q + p) a₁ b₁ ∧ ‖a₁ - a‖ < 1 ∧ ‖b₁ - b‖ < 1 from
    hM p₀ x₀ y₀ h0 hx0 hy0
  have hgen : ∀ g ∈ {p : Pt la | ∀ x y, HasAffineCoordinates₂ p x y → 1 < ‖x‖ ∧ ‖x‖ ≤ 1 * ‖y‖}, ∀ q a b, HasAffineCoordinates₂ q a b → ‖a‖ ≤ 1 → ‖b‖ = 1 →
      ∃ a₁ b₁, HasAffineCoordinates₂ (q + g) a₁ b₁ ∧ ‖a₁ - a‖ < 1 ∧ ‖b₁ - b‖ < 1 := by
    intro g hg q a b hq ha hb
    by_cases hgc : ∃ u v, HasAffineCoordinates₂ g u v
    · obtain ⟨u, v, hgc⟩ := hgc
      exact exists_coords_add_near_of_one_lt_norm htwo hla hq hgc ha hb (hg u v hgc).1
    · rw [eq_zero_of_not_exists_coords g hgc, add_zero]; exact ⟨a, b, hq, by simp, by simp⟩
  have hnegs : ∀ g ∈ {p : Pt la | ∀ x y, HasAffineCoordinates₂ p x y → 1 < ‖x‖ ∧ ‖x‖ ≤ 1 * ‖y‖},
      -g ∈ {p : Pt la | ∀ x y, HasAffineCoordinates₂ p x y → 1 < ‖x‖ ∧ ‖x‖ ≤ 1 * ‖y‖} := by
    intro g hg x y hc
    have hc' := coords_neg hc
    rw [neg_neg] at hc'
    have h5 := hg x (-y) hc'
    rwa [norm_neg] at h5
  unfold NearOriginSubgroup at hp
  induction hp using AddSubgroup.closure_induction'' with
  | mem g hg => exact hgen g hg
  | neg_mem g hg => exact hgen (-g) (hnegs g hg)
  | zero => intro q a b hq _ _; exact ⟨a, b, by rwa [add_zero], by simp, by simp⟩
  | add g g' _ _ ih ih' =>
    intro q a b hq ha hb
    obtain ⟨a₁, b₁, h1, h1x, h1y⟩ := ih q a b hq ha hb
    have ha1 : ‖a₁‖ ≤ 1 := by
      have e1 : a₁ = a + (a₁ - a) := by ring
      rw [e1]; exact ultrametric_norm_add_le_of_le₁₁ ha h1x.le
    have hb1 : ‖b₁‖ = 1 := by
      have e1 : b₁ = b + (b₁ - b) := by ring
      rw [e1, ultrametric_norm_add_eq_of_norm_lt (by rw [hb]; exact h1y), hb]
    obtain ⟨a₂, b₂, h2, h2x, h2y⟩ := ih' (q + g) a₁ b₁ h1 ha1 hb1
    refine ⟨a₂, b₂, by rw [← add_assoc]; exact h2, ?_, ?_⟩
    · have e1 : a₂ - a = (a₂ - a₁) + (a₁ - a) := by ring
      rw [e1]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h2x h1x)
    · have e1 : b₂ - b = (b₂ - b₁) + (b₁ - b) := by ring
      rw [e1]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h2y h1y)

end PadicSections.G.LocalCurveModels
