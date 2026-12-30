import Gln.ArtinConjecture.GaloisFields.LFunctions.LowerBounds.SimpleZeroLocalBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.LowerBounds.AsymptoticInequalities
set_option autoImplicit false
open Complex Metric Set
noncomputable section
namespace ArtinGaloisProofs.LowerBoundNearExceptionalZero

theorem rpow_neg_nat (L : ℝ) (hL : 0 < L) (k : ℕ) : L ^ (-(k : ℝ)) = 1 / L ^ k := by
  rw [Real.rpow_neg hL.le, Real.rpow_natCast, one_div]

theorem exp_log_pow (L : ℝ) (hL : 0 < L) (k : ℕ) : Real.exp (k * Real.log L) = L ^ k := by
  rw [← Real.log_pow, Real.exp_log (pow_pos hL k)]

set_option maxHeartbeats 800000 in
theorem pointwise (f : ℂ → ℂ) (L Eb ε θ B₀ U : ℝ) (z : ℂ) (m : ℝ) (hε : 0 < ε) (hB : 0 ≤ B₀)
    (hL24 : 24 ≤ L) (hθ : 2 / L ^ 2 < θ)
    (hmain : B₀ + Real.log 4 + 3 * Real.log L + ε / 4 * L + 24 * (B₀ + 5 * Real.log L + ε / 2 * L + 1) / L ≤ ε * L)
    (hzre : |z.re| ≤ 1 / L ^ 3) (hzim : |z.im| ≤ Eb)
    (hfd : DifferentiableOn ℂ f {w | -θ < w.re})
    (hU : ∀ w : ℂ, -(1 / L ^ 2) ≤ w.re → w.re ≤ 1 → |w.im| ≤ Eb + 1 → ‖f w‖ ≤ U)
    (hUB : Real.log (2 * U) ≤ B₀ + ε / 4 * L)
    (hlow : ∀ y : ℝ, |y| ≤ Eb → 1 / L ^ 3 * Real.exp (-(ε / 4 * L)) ≤ ‖f (((2 / L ^ 3 : ℝ) : ℂ) + (y : ℂ) * I)‖)
    (hzero : ∀ ζ₁ ζ₂ : ℂ, -(1 / L ^ 2) ≤ ζ₁.re → |ζ₁.im| ≤ Eb + 1 → -(1 / L ^ 2) ≤ ζ₂.re → |ζ₂.im| ≤ Eb + 1 →
      f ζ₁ = 0 → f ζ₂ = 0 → ζ₁ = ζ₂ ∧ deriv f ζ₁ ≠ 0)
    (hm : (∃ z₀ : ℂ, |z₀.im| ≤ Eb + 1 ∧ -(1 / L ^ 2) ≤ z₀.re ∧ f z₀ = 0 ∧ m = min 1 ‖z - z₀‖) ∨
      (m = 1 ∧ ∀ z₀ : ℂ, |z₀.im| ≤ Eb + 1 → -(1 / L ^ 2) ≤ z₀.re → f z₀ ≠ 0)) :
    Real.exp (-(ε * L)) * m ≤ ‖f z‖ ∧ ‖f z‖ ≤ Real.exp (ε * L) * m := by
  have hL : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  set R : ℝ := 1 / L ^ 2 with hRdef
  set x : ℝ := 2 / L ^ 3 with hxdef
  set l : ℝ := 1 / L ^ 3 * Real.exp (-(ε / 4 * L)) with hldef
  have hL2 : 0 < L ^ 2 := by positivity
  have hL3 : 0 < L ^ 3 := by positivity
  have hR : 0 < R := by positivity
  have hR1 : R ≤ 1 := by rw [hRdef, div_le_one hL2]; nlinarith
  have hx0 : 0 < x := by positivity
  have hR12 : R ≤ 1 / 2 := by rw [hRdef, div_le_div_iff₀ hL2 (by norm_num)]; nlinarith
  have hRL : L ^ 3 = L * L ^ 2 := by ring
  have hx3 : 3 / L ^ 3 ≤ R / 8 := by
    rw [hRdef, div_div, div_le_div_iff₀ hL3 (by positivity), hRL]; nlinarith
  have hxR : x ≤ R := by
    rw [hxdef, hRdef, div_le_div_iff₀ hL3 hL2, hRL]; nlinarith
  set c : ℂ := ((x : ℝ) : ℂ) + (z.im : ℂ) * I with hcdef
  have hcre : c.re = x := by simp [hcdef]
  have hcim : c.im = z.im := by simp [hcdef]
  have hzc : ‖z - c‖ ≤ 3 / L ^ 3 := by
    have : z - c = ((z.re - x : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hcdef]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_le.1 hzre
    have e2 : 2 / L ^ 3 = 2 * (1 / L ^ 3) := by ring
    have e3 : 3 / L ^ 3 = 3 * (1 / L ^ 3) := by ring
    rw [abs_le, hxdef, e2, e3]; constructor <;> linarith
  have hzc8 : ‖z - c‖ ≤ R / 8 := hzc.trans hx3
  have hreg : ∀ w ∈ closedBall c R, -(1 / L ^ 2) ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ Eb + 1 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 : |w.re - c.re| ≤ R := (abs_re_le_norm (w - c)).trans hw |>.trans_eq' (by simp)
    have h2 : |w.im - c.im| ≤ R := (abs_im_le_norm (w - c)).trans hw |>.trans_eq' (by simp)
    rw [hcre] at h1; rw [hcim] at h2
    have h1' := abs_le.1 h1; have h2' := abs_le.1 h2
    have hzim' := abs_le.1 hzim
    refine ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hfd2 : DifferentiableOn ℂ f (ball c (2 * R)) := by
    apply hfd.mono
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 : |w.re - c.re| < 2 * R := lt_of_le_of_lt ((abs_re_le_norm (w - c)).trans_eq' (by simp)) hw
    rw [hcre] at h1
    have := abs_lt.1 h1
    show -θ < w.re
    have : 2 * R = 2 / L ^ 2 := by rw [hRdef]; ring
    linarith
  have hUc : ∀ w ∈ closedBall c R, ‖f w‖ ≤ U := fun w hw => hU w (hreg w hw).1 (hreg w hw).2.1 (hreg w hw).2.2
  have hl : 0 < l := by positivity
  have hlc : l ≤ ‖f c‖ := hlow z.im hzim
  have hzero' : ∀ ζ₁ ∈ closedBall c R, ∀ ζ₂ ∈ closedBall c R, f ζ₁ = 0 → f ζ₂ = 0 → ζ₁ = ζ₂ ∧ deriv f ζ₁ ≠ 0 :=
    fun ζ₁ h₁ ζ₂ h₂ => hzero ζ₁ ζ₂ (hreg ζ₁ h₁).1 (hreg ζ₁ h₁).2.2 (hreg ζ₂ h₂).1 (hreg ζ₂ h₂).2.2
  have hstep := local_step f c z R U l hR hR1 hfd2 hUc hl hlc hzc8 hzero'
  set s := 8 * (Real.log (2 * U / (R * l)) + 1) * ‖z - c‖ / R with hsdef
  have hcc : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hU0 : l ≤ U := hlc.trans (hUc c hcc)
  have hUp : 0 < U := lt_of_lt_of_le hl hU0
  have hlogl : Real.log l = -(3 * Real.log L) - ε / 4 * L := by
    rw [hldef, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv,
      Real.log_pow]; push_cast; ring
  have hlogR : Real.log R = -(2 * Real.log L) := by
    rw [hRdef, one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  have hq : Real.log (2 * U / (R * l)) = Real.log (2 * U) - Real.log R - Real.log l := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hR.ne' hl.ne']; ring
  have hq1 : 0 ≤ Real.log (2 * U / (R * l)) + 1 := by
    have : 1 ≤ 2 * U / (R * l) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith [Real.log_nonneg this]
  have hs : s ≤ 24 * (B₀ + 5 * Real.log L + ε / 2 * L + 1) / L := by
    have h1 : s ≤ 8 * (Real.log (2 * U / (R * l)) + 1) * (3 / L ^ 3) / R := by
      rw [hsdef]; apply div_le_div_of_nonneg_right _ hR.le
      exact mul_le_mul_of_nonneg_left hzc (by positivity)
    have h2 : 8 * (Real.log (2 * U / (R * l)) + 1) * (3 / L ^ 3) / R =
        24 * (Real.log (2 * U / (R * l)) + 1) / L := by
      rw [hRdef]; field_simp; ring
    have h3 : Real.log (2 * U / (R * l)) ≤ B₀ + 5 * Real.log L + ε / 2 * L := by
      rw [hq, hlogl, hlogR]; linarith
    rw [h2] at h1
    refine h1.trans ?_
    apply div_le_div_of_nonneg_right _ hL.le
    linarith
  have hs0 : 0 ≤ s := by rw [hsdef]; positivity
  set S := 24 * (B₀ + 5 * Real.log L + ε / 2 * L + 1) / L with hSdef
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlowf : Real.exp (-(ε * L)) ≤ l * Real.exp (-s) := by
    have : l * Real.exp (-s) = Real.exp (-(3 * Real.log L) - ε / 4 * L - s) := by
      rw [hldef, Real.exp_sub, Real.exp_sub, Real.exp_neg, ← exp_log_pow L hL 3, Real.exp_neg, Real.exp_neg]
      push_cast; field_simp
    rw [this]; apply Real.exp_le_exp.2; linarith
  have hlogU : Real.log U ≤ Real.log (2 * U) := Real.log_le_log hUp (by linarith)
  rcases hstep with ⟨ζ, hζ, hfζ, hzζ, hA1, hA2⟩ | ⟨hnz, hB1, hB2⟩
  · have hζR : ζ ∈ closedBall c R := closedBall_subset_closedBall (by linarith) hζ
    have hζreg := hreg ζ hζR
    have hmζ : m = ‖z - ζ‖ := by
      rcases hm with ⟨z₀, hz₀i, hz₀r, hfz₀, hm0⟩ | ⟨_, hno⟩
      · have := (hzero z₀ ζ hz₀r hz₀i hζreg.1 hζreg.2.2 hfz₀ hfζ).1
        rw [hm0, this, min_eq_right hzζ]
      · exact absurd hfζ (hno ζ hζreg.2.2 hζreg.1)
    rw [hmζ]
    constructor
    · calc Real.exp (-(ε * L)) * ‖z - ζ‖ ≤ l * Real.exp (-s) * ‖z - ζ‖ :=
            mul_le_mul_of_nonneg_right hlowf (norm_nonneg _)
        _ ≤ ‖f z‖ := hA1
    · refine hA2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have : 2 * U / R * Real.exp s = Real.exp (Real.log (2 * U) + 2 * Real.log L + s) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
        have h2 := exp_log_pow L hL 2
        push_cast at h2
        rw [h2, hRdef]; field_simp
      rw [this]; apply Real.exp_le_exp.2; linarith
  · have hm1 : R / 4 ≤ m ∧ m ≤ 1 := by
      rcases hm with ⟨z₀, hz₀i, hz₀r, hfz₀, hm0⟩ | ⟨hm0, _⟩
      · have hfar : R / 4 ≤ ‖z - z₀‖ := by
          by_contra hlt
          push Not at hlt
          apply hnz z₀ _ hfz₀
          rw [mem_closedBall, dist_eq_norm]
          have := norm_sub_le (z₀ - z) (c - z)
          have h5 : z₀ - z - (c - z) = z₀ - c := by ring
          rw [h5, norm_sub_rev z₀ z, norm_sub_rev c z] at this
          linarith
        rw [hm0]
        exact ⟨le_min (by linarith) hfar, min_le_left _ _⟩
      · rw [hm0]; exact ⟨by linarith, le_refl _⟩
    constructor
    · calc Real.exp (-(ε * L)) * m ≤ Real.exp (-(ε * L)) := mul_le_of_le_one_right (Real.exp_pos _).le hm1.2
        _ ≤ l * Real.exp (-s) := hlowf
        _ ≤ ‖f z‖ := hB1
    · refine hB2.trans ?_
      have : U * Real.exp s * (4 / R) = Real.exp (Real.log U + Real.log 4 + 2 * Real.log L + s) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hUp, Real.exp_log (by norm_num)]
        have h2 := exp_log_pow L hL 2
        push_cast at h2
        rw [h2, hRdef]; field_simp
      have h4 : U * Real.exp s * (4 / R) ≤ Real.exp (ε * L) := by
        rw [this]; apply Real.exp_le_exp.2; linarith
      have h5 : U * Real.exp s ≤ Real.exp (ε * L) * (R / 4) := by
        have : U * Real.exp s = U * Real.exp s * (4 / R) * (R / 4) := by field_simp
        rw [this]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
      exact h5.trans (mul_le_mul_of_nonneg_left hm1.1 (Real.exp_pos _).le)

end ArtinGaloisProofs.LowerBoundNearExceptionalZero
