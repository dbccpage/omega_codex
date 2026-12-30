import Gln.ArtinConjecture.GaloisFields.LFunctions.ConvexityBound.ThreeLines
set_option autoImplicit false
open Complex Metric Set Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s3a

theorem rpow_split {A₁ A₂ P a b τ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hP : 1 ≤ P) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hb : 0 ≤ b) :
    (A₁ * P ^ a) ^ (1 - τ) * (A₂ * P ^ b) ^ τ ≤ max A₁ A₂ * P ^ (a * (1 - τ) + b) := by
  have hP0 : 0 ≤ P := by linarith
  rw [Real.mul_rpow hA₁ (Real.rpow_nonneg hP0 _), Real.mul_rpow hA₂ (Real.rpow_nonneg hP0 _),
    ← Real.rpow_mul hP0, ← Real.rpow_mul hP0]
  have hM : 0 ≤ max A₁ A₂ := le_trans hA₁ (le_max_left _ _)
  have h1 : A₁ ^ (1 - τ) * A₂ ^ τ ≤ max A₁ A₂ := by
    calc A₁ ^ (1 - τ) * A₂ ^ τ ≤ (max A₁ A₂) ^ (1 - τ) * (max A₁ A₂) ^ τ :=
          mul_le_mul (Real.rpow_le_rpow hA₁ (le_max_left _ _) (by linarith))
            (Real.rpow_le_rpow hA₂ (le_max_right _ _) hτ0) (Real.rpow_nonneg hA₂ _) (Real.rpow_nonneg hM _)
      _ = max A₁ A₂ := by
          rcases eq_or_lt_of_le hM with h | h
          · rw [← h]; rcases eq_or_lt_of_le hτ0 with h' | h'
            · rw [← h', sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
            · rw [Real.zero_rpow h'.ne', mul_zero]
          · rw [← Real.rpow_add h]; simp
  have h2 : P ^ (a * (1 - τ)) * P ^ (b * τ) ≤ P ^ (a * (1 - τ) + b) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hP (by nlinarith)
  calc A₁ ^ (1 - τ) * P ^ (a * (1 - τ)) * (A₂ ^ τ * P ^ (b * τ))
      = (A₁ ^ (1 - τ) * A₂ ^ τ) * (P ^ (a * (1 - τ)) * P ^ (b * τ)) := by ring
    _ ≤ max A₁ A₂ * P ^ (a * (1 - τ) + b) :=
        mul_le_mul h1 h2 (by positivity) hM

set_option maxHeartbeats 800000 in
theorem conv_main (θ B B' L₀ : ℝ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2) : ∃ C : ℝ, ∀ e > (0 : ℝ), ∃ K : ℝ,
    ∀ (Q : ℝ) (f : ℂ → ℂ), Hyp θ B B' L₀ Q f → ∀ z : ℂ, -θ ≤ z.re → z.re ≤ 1 →
      ‖f (z / 2)‖ ≤ K * ‖z + 1‖ * (Q * (1 + ‖z‖)) ^ (C * max (-z.re) 0 + e) := by
  set p := max B' 0 with hpdef
  have hp : 0 ≤ p := le_max_right _ _
  refine ⟨p / θ, fun e he => ?_⟩
  have hC : 0 ≤ p / θ := by positivity
  set ε := min (1 / 2) (e * θ / (8 * (p + 1))) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε ≤ e * θ / (8 * (p + 1)) := min_le_right _ _
  set e' := e / 2 with he'def
  have he' : 0 < e' := by positivity
  obtain ⟨K₁, hK₁0, hK₁⟩ := norm_le_conductor_rpow_on_right_strip θ B B' L₀ ε e' hθ hε hε1 he'
  set A₁ := 2 * max B 1 * Real.exp 1 * Real.exp (p ^ 2 / 4) with hA₁
  set A₂ := K₁ * 4 ^ e' * Real.exp 1 * Real.exp (e' ^ 2 / 4) with hA₂
  have hA₁0 : 0 ≤ A₁ := by have := le_trans zero_le_one (le_max_right B 1); positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨max (K₁ * 7 ^ e') (3 / 2 * max A₁ A₂ * 2 ^ (p / θ + e)), ?_⟩
  intro Q f H z hz1 hz2
  have hQ := H.Q1
  set X := Q * (1 + ‖z‖) with hXdef
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hQ (by linarith [norm_nonneg z])
  set m := max (-z.re) 0 with hmdef
  have hm0 : 0 ≤ m := le_max_right _ _
  have hm1 : m ≤ 1 / 2 := max_le (by linarith) (by norm_num)
  have hhalfRe : (z / 2).re = z.re / 2 := by simp
  have hhalfIm : (z / 2).im = z.im / 2 := by simp
  have hz1n : 1 / 2 ≤ ‖z + 1‖ := by
    have := re_le_norm (z + 1); rw [add_re, one_re] at this; linarith
  have hXe : 0 ≤ X ^ (p / θ * m + e) := Real.rpow_nonneg (by linarith) _
  rcases le_or_gt ε (z.re / 2) with hc | hc
  ·
    have h0 := hK₁ Q f H (z / 2) (by rw [hhalfRe]; exact hc) (by rw [hhalfRe]; linarith)
    have hzz : ‖z / 2‖ ≤ ‖z + 1‖ := by
      rw [norm_div, Complex.norm_two]
      have : ‖z‖ ≤ ‖z + 1‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
        simp [Complex.normSq_apply]; nlinarith
      linarith [norm_nonneg z]
    have hY : Q * (7 + |(z / 2).im|) ≤ 7 * X := by
      rw [hhalfIm, hXdef]
      have : |z.im / 2| ≤ ‖z‖ := by
        rw [abs_div, abs_two]; linarith [abs_im_le_norm z, norm_nonneg z]
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ Q), norm_nonneg z,
        mul_nonneg (by linarith : (0 : ℝ) ≤ Q) (norm_nonneg z)]
    have hYe : (Q * (7 + |(z / 2).im|)) ^ e' ≤ 7 ^ e' * X ^ (p / θ * m + e) := by
      calc (Q * (7 + |(z / 2).im|)) ^ e' ≤ (7 * X) ^ e' :=
            Real.rpow_le_rpow (by positivity) hY he'.le
        _ = 7 ^ e' * X ^ e' := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 7 ^ e' * X ^ (p / θ * m + e) := by
            gcongr
            have := mul_nonneg hC hm0; linarith
    calc ‖f (z / 2)‖ ≤ K₁ * ‖z / 2‖ * (Q * (7 + |(z / 2).im|)) ^ e' := h0
      _ ≤ K₁ * ‖z + 1‖ * (7 ^ e' * X ^ (p / θ * m + e)) := by gcongr
      _ = (K₁ * 7 ^ e') * ‖z + 1‖ * X ^ (p / θ * m + e) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  ·
    have hR : ∀ w : ℂ, w.re = ε → ‖f w‖ ≤ K₁ * ‖w‖ * (Q * (7 + |w.im|)) ^ e' :=
      fun w hw => hK₁ Q f H w hw.ge (by rw [hw]; exact hε1)
    set τ := ((z / 2).re + θ / 2) / (ε + θ / 2) with hτ
    have hτ0 : 0 ≤ τ := div_nonneg (by rw [hhalfRe]; linarith) (by linarith)
    have hτ1 : τ ≤ 1 := (div_le_one (by linarith)).mpr (by rw [hhalfRe]; linarith)
    set P := Q * (2 + |(z / 2).im|) with hPdef
    have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hQ (by linarith [abs_nonneg (z / 2).im])
    have h0 : ‖f (z / 2) / (z / 2 + 1)‖ ≤ (A₁ * P ^ p) ^ (1 - τ) * (A₂ * P ^ e') ^ τ :=
      norm_le_threeLines_localised H hθ hθ2 hε hε1 hK₁0 he' hR (z / 2) (by rw [hhalfRe]; linarith) (by rw [hhalfRe]; linarith)
    have h1 : (A₁ * P ^ p) ^ (1 - τ) * (A₂ * P ^ e') ^ τ ≤ max A₁ A₂ * P ^ (p * (1 - τ) + e') :=
      rpow_split hA₁0 hA₂0 hP hτ0 hτ1 he'.le
    have hex : p * (1 - τ) + e' ≤ p / θ * m + e := by
      have h1τ : 1 - τ ≤ 2 * ε / θ + m / θ := by
        have e1 : 1 - τ = (ε - z.re / 2) / (ε + θ / 2) := by
          rw [hτ, hhalfRe]; field_simp; try ring
        rw [e1, div_le_iff₀ (by linarith)]
        have hmz : -z.re ≤ m := le_max_left _ _
        have : (2 * ε / θ + m / θ) * (ε + θ / 2) ≥ (2 * ε / θ + m / θ) * (θ / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have e2 : (2 * ε / θ + m / θ) * (θ / 2) = ε + m / 2 := by field_simp; try ring
        linarith
      have hpe : p * (2 * ε / θ) ≤ e / 4 := by
        have : p * (2 * ε / θ) ≤ p * (2 * (e * θ / (8 * (p + 1))) / θ) := by gcongr
        have e3 : p * (2 * (e * θ / (8 * (p + 1))) / θ) = e / 4 * (p / (p + 1)) := by field_simp; try ring
        have : p / (p + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        nlinarith
      have : p * (1 - τ) ≤ p * (2 * ε / θ + m / θ) := mul_le_mul_of_nonneg_left h1τ hp
      have e5 : p * (2 * ε / θ + m / θ) = p * (2 * ε / θ) + p / θ * m := by ring
      linarith [he'def]
    have hx0 : 0 ≤ p * (1 - τ) + e' := by have := mul_nonneg hp (by linarith : (0 : ℝ) ≤ 1 - τ); linarith
    have hPX : P ≤ 2 * X := by
      rw [hPdef, hXdef, hhalfIm]
      have : |z.im / 2| ≤ ‖z‖ := by rw [abs_div, abs_two]; linarith [abs_im_le_norm z, norm_nonneg z]
      have h5 := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ Q by linarith)
      have h6 := mul_nonneg (show (0 : ℝ) ≤ Q by linarith) (norm_nonneg z)
      calc Q * (2 + |z.im / 2|) = 2 * Q + Q * |z.im / 2| := by ring
        _ ≤ 2 * Q + 2 * (Q * ‖z‖) := by linarith
        _ = 2 * (Q * (1 + ‖z‖)) := by ring
    have hPx : P ^ (p * (1 - τ) + e') ≤ 2 ^ (p / θ + e) * X ^ (p / θ * m + e) := by
      calc P ^ (p * (1 - τ) + e') ≤ (2 * X) ^ (p * (1 - τ) + e') := Real.rpow_le_rpow (by linarith) hPX hx0
        _ = 2 ^ (p * (1 - τ) + e') * X ^ (p * (1 - τ) + e') := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 2 ^ (p / θ + e) * X ^ (p / θ * m + e) := by
            apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hX hex) (Real.rpow_nonneg (by linarith) _)
              (Real.rpow_nonneg (by norm_num) _)
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : p / θ * m ≤ p / θ := by nlinarith
            linarith
    have hg : ‖f (z / 2) / (z / 2 + 1)‖ ≤ max A₁ A₂ * (2 ^ (p / θ + e) * X ^ (p / θ * m + e)) :=
      h0.trans (h1.trans (mul_le_mul_of_nonneg_left hPx (le_trans hA₁0 (le_max_left _ _))))
    have hw1 : ‖z / 2 + 1‖ ≤ 3 / 2 * ‖z + 1‖ := by
      have : z / 2 + 1 = ((z + 1) + 1) / 2 := by ring
      rw [this, norm_div, Complex.norm_two]
      have := norm_add_le (z + 1) 1
      rw [norm_one] at this
      linarith
    have hne : z / 2 + 1 ≠ 0 := by
      intro h0'; have h3 := congrArg Complex.re h0'; rw [add_re, hhalfRe, one_re, zero_re] at h3; linarith
    have hfz : ‖f (z / 2)‖ = ‖f (z / 2) / (z / 2 + 1)‖ * ‖z / 2 + 1‖ := by
      rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
    rw [hfz]
    have hM0 : 0 ≤ max A₁ A₂ := le_trans hA₁0 (le_max_left _ _)
    calc ‖f (z / 2) / (z / 2 + 1)‖ * ‖z / 2 + 1‖
        ≤ max A₁ A₂ * (2 ^ (p / θ + e) * X ^ (p / θ * m + e)) * (3 / 2 * ‖z + 1‖) :=
          mul_le_mul hg hw1 (norm_nonneg _) (by positivity)
      _ = (3 / 2 * max A₁ A₂ * 2 ^ (p / θ + e)) * ‖z + 1‖ * X ^ (p / θ * m + e) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end ArtinGaloisProofs.a12_s3a
