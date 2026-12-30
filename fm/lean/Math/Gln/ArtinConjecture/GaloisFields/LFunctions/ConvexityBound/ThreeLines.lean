import Gln.ArtinConjecture.GaloisFields.LFunctions.ConvexityBound.RightStripBound
set_option autoImplicit false
open Complex Metric Set Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s3a
open Complex.HadamardThreeLines

theorem norm_exp_sq (w : ℂ) (t₀ : ℝ) : ‖exp ((w - t₀ * I) ^ 2)‖ = Real.exp (w.re ^ 2 - (w.im - t₀) ^ 2) := by
  rw [Complex.norm_exp]; congr 1; simp [sq, Complex.mul_re]

theorem one_add_norm_le (w : ℂ) (t₀ : ℝ) (h : |w.re| ≤ 1 / 2) :
    1 + ‖w‖ ≤ (2 + |t₀|) * (1 + |w.im - t₀|) := by
  have h1 := Complex.norm_le_abs_re_add_abs_im w
  have h2 : |w.im| ≤ |t₀| + |w.im - t₀| := by
    have := abs_add_le t₀ (w.im - t₀); simp only [add_sub_cancel] at this; linarith
  nlinarith [abs_nonneg t₀, abs_nonneg (w.im - t₀)]

theorem seven_add_le (w : ℂ) (t₀ : ℝ) : 7 + |w.im| ≤ 4 * (2 + |t₀|) * (1 + |w.im - t₀|) := by
  have h2 : |w.im| ≤ |t₀| + |w.im - t₀| := by
    have := abs_add_le t₀ (w.im - t₀); simp only [add_sub_cancel] at this; linarith
  nlinarith [abs_nonneg t₀, abs_nonneg (w.im - t₀)]

theorem norm_le_threeLines_localised {θ B B' L₀ Q : ℝ} {f : ℂ → ℂ} (H : Hyp θ B B' L₀ Q f) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    {ε K₁ e' : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hK₁ : 0 ≤ K₁) (he' : 0 < e')
    (hR : ∀ w : ℂ, w.re = ε → ‖f w‖ ≤ K₁ * ‖w‖ * (Q * (7 + |w.im|)) ^ e')
    (w₀ : ℂ) (h1 : -θ / 2 ≤ w₀.re) (h2 : w₀.re ≤ ε) :
    ‖f w₀ / (w₀ + 1)‖ ≤
      (2 * max B 1 * Real.exp 1 * Real.exp ((max B' 0) ^ 2 / 4) * (Q * (2 + |w₀.im|)) ^ (max B' 0)) ^
        (1 - (w₀.re + θ / 2) / (ε + θ / 2)) *
      (K₁ * 4 ^ e' * Real.exp 1 * Real.exp (e' ^ 2 / 4) * (Q * (2 + |w₀.im|)) ^ e') ^
        ((w₀.re + θ / 2) / (ε + θ / 2)) := by
  set t₀ := w₀.im with ht₀
  set P := Q * (2 + |t₀|) with hPdef
  set p := max B' 0 with hpdef
  have hp : 0 ≤ p := le_max_right _ _
  have hQ := H.Q1
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hQ (by linarith [abs_nonneg t₀])
  set ψ : ℂ → ℂ := fun w => f w / (w + 1) * exp ((w - t₀ * I) ^ 2) with hψ
  have hden : ∀ w : ℂ, -θ / 2 ≤ w.re → 1 / 2 ≤ ‖w + 1‖ := by
    intro w hw
    have := re_le_norm (w + 1); rw [add_re, one_re] at this; linarith
  have hsq : ∀ w : ℂ, -θ / 2 ≤ w.re → w.re ≤ ε → |w.re| ≤ 1 / 2 := by
    intro w ha hb; rw [abs_le]; constructor <;> linarith
  have gb : ∀ w : ℂ, -θ / 2 ≤ w.re → w.re ≤ ε →
      ‖ψ w‖ ≤ 2 * max B 1 * Real.exp 1 * Real.exp (p ^ 2 / 4) * P ^ p := by
    intro w ha hb
    have hre := hsq w ha hb
    have hX1 : 1 ≤ Q * (1 + ‖w‖) := one_le_mul_of_one_le_of_one_le hQ (by linarith [norm_nonneg w])
    have hfw : ‖f w‖ ≤ max B 1 * (Q * (1 + ‖w‖)) ^ p := by
      have h0 := H.bd w ha
      have hxp : (Q * (1 + ‖w‖)) ^ B' ≤ (Q * (1 + ‖w‖)) ^ p := Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)
      have hnn : 0 ≤ (Q * (1 + ‖w‖)) ^ B' := Real.rpow_nonneg (by linarith) _
      calc ‖f w‖ ≤ B * (Q * (1 + ‖w‖)) ^ B' := h0
        _ ≤ max B 1 * (Q * (1 + ‖w‖)) ^ B' := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
        _ ≤ max B 1 * (Q * (1 + ‖w‖)) ^ p :=
            mul_le_mul_of_nonneg_left hxp (le_trans zero_le_one (le_max_right _ _))
    set s := w.im - t₀ with hs
    have hXP : Q * (1 + ‖w‖) ≤ P * (1 + |s|) := by
      rw [hPdef, mul_assoc]; exact mul_le_mul_of_nonneg_left (one_add_norm_le w t₀ hre) (by linarith)
    have hXp : (Q * (1 + ‖w‖)) ^ p ≤ P ^ p * (1 + |s|) ^ p := by
      rw [← Real.mul_rpow (by linarith) (by positivity)]
      exact Real.rpow_le_rpow (by linarith) hXP hp
    have hg := gauss_bd p hp s
    have hE : Real.exp (w.re ^ 2 - s ^ 2) ≤ Real.exp 1 * Real.exp (-s ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : w.re ^ 2 ≤ 1 := by nlinarith [abs_le.mp hre, sq_abs w.re]
      linarith
    have hw1 := hden w ha
    have hq : ‖f w / (w + 1)‖ ≤ 2 * (max B 1 * (P ^ p * (1 + |s|) ^ p)) := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      have hB1 : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right _ _)
      have := mul_le_mul_of_nonneg_left hXp hB1
      have hpos : 0 ≤ max B 1 * (P ^ p * (1 + |s|) ^ p) := by positivity
      nlinarith
    rw [hψ]; simp only
    rw [norm_mul, norm_exp_sq]
    have hPp : 0 ≤ P ^ p := Real.rpow_nonneg (by linarith) _
    have hB1 : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right _ _)
    calc ‖f w / (w + 1)‖ * Real.exp (w.re ^ 2 - s ^ 2)
        ≤ 2 * (max B 1 * (P ^ p * (1 + |s|) ^ p)) * (Real.exp 1 * Real.exp (-s ^ 2)) :=
          mul_le_mul hq hE (Real.exp_pos _).le (by positivity)
      _ = 2 * max B 1 * Real.exp 1 * P ^ p * ((1 + |s|) ^ p * Real.exp (-s ^ 2)) := by ring
      _ ≤ 2 * max B 1 * Real.exp 1 * P ^ p * Real.exp (p ^ 2 / 4) := by gcongr
      _ = 2 * max B 1 * Real.exp 1 * Real.exp (p ^ 2 / 4) * P ^ p := by ring
  have rb : ∀ w : ℂ, w.re = ε →
      ‖ψ w‖ ≤ K₁ * 4 ^ e' * Real.exp 1 * Real.exp (e' ^ 2 / 4) * P ^ e' := by
    intro w hw
    have hre : |w.re| ≤ 1 / 2 := by rw [hw, abs_of_pos hε]; exact hε1
    set s := w.im - t₀ with hs
    have hww : ‖w‖ ≤ ‖w + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]; nlinarith
    have hw1 := hden w (by linarith)
    have hY : Q * (7 + |w.im|) ≤ 4 * P * (1 + |s|) := by
      rw [hPdef]
      have := mul_le_mul_of_nonneg_left (seven_add_le w t₀) (show 0 ≤ Q by linarith)
      nlinarith
    have hYe : (Q * (7 + |w.im|)) ^ e' ≤ 4 ^ e' * P ^ e' * (1 + |s|) ^ e' := by
      rw [← Real.mul_rpow (by norm_num) (by linarith), ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hY he'.le
    have hq : ‖f w / (w + 1)‖ ≤ K₁ * (4 ^ e' * P ^ e' * (1 + |s|) ^ e') := by
      rw [norm_div, div_le_iff₀ (by linarith)]
      have h0 := hR w hw
      have hYn : 0 ≤ (Q * (7 + |w.im|)) ^ e' := Real.rpow_nonneg (by positivity) _
      calc ‖f w‖ ≤ K₁ * ‖w‖ * (Q * (7 + |w.im|)) ^ e' := h0
        _ ≤ K₁ * ‖w + 1‖ * (4 ^ e' * P ^ e' * (1 + |s|) ^ e') := by gcongr
        _ = K₁ * (4 ^ e' * P ^ e' * (1 + |s|) ^ e') * ‖w + 1‖ := by ring
    have hg := gauss_bd e' he'.le s
    have hE : Real.exp (w.re ^ 2 - s ^ 2) ≤ Real.exp 1 * Real.exp (-s ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : w.re ^ 2 ≤ 1 := by nlinarith [abs_le.mp hre, sq_abs w.re]
      linarith
    rw [hψ]; simp only
    rw [norm_mul, norm_exp_sq]
    calc ‖f w / (w + 1)‖ * Real.exp (w.re ^ 2 - s ^ 2)
        ≤ K₁ * (4 ^ e' * P ^ e' * (1 + |s|) ^ e') * (Real.exp 1 * Real.exp (-s ^ 2)) :=
          mul_le_mul hq hE (Real.exp_pos _).le (by positivity)
      _ = K₁ * 4 ^ e' * Real.exp 1 * P ^ e' * ((1 + |s|) ^ e' * Real.exp (-s ^ 2)) := by ring
      _ ≤ K₁ * 4 ^ e' * Real.exp 1 * P ^ e' * Real.exp (e' ^ 2 / 4) := by gcongr
      _ = K₁ * 4 ^ e' * Real.exp 1 * Real.exp (e' ^ 2 / 4) * P ^ e' := by ring
  have hul : -θ / 2 < ε := by linarith
  have hD : DifferentiableOn ℂ ψ (verticalClosedStrip (-θ / 2) ε) := by
    intro w hw
    have hw' : w.re ∈ Icc (-θ / 2) ε := hw
    have hfa : DifferentiableAt ℂ f w := (H.an w (by show -θ < w.re; linarith [hw'.1])).differentiableAt
    have hne : w + 1 ≠ 0 := by
      intro h0; have := hden w hw'.1; rw [h0, norm_zero] at this; linarith
    exact ((hfa.div (differentiableAt_id.add (differentiableAt_const 1)) hne).mul
      (((differentiableAt_id.sub (differentiableAt_const _)).pow 2).cexp)).differentiableWithinAt
  have hsub : verticalStrip (-θ / 2) ε ⊆ verticalClosedStrip (-θ / 2) ε := preimage_mono Ioo_subset_Icc_self
  have hDC : DiffContOnCl ℂ ψ (verticalStrip (-θ / 2) ε) :=
    ⟨hD.mono hsub, hD.continuousOn.mono (closure_minimal hsub (isClosed_Icc.preimage continuous_re))⟩
  have hBd : BddAbove ((norm ∘ ψ) '' verticalClosedStrip (-θ / 2) ε) :=
    ⟨_, by rintro _ ⟨w, hw, rfl⟩; exact gb w hw.1 hw.2⟩
  have ha : ∀ w ∈ re ⁻¹' {-θ / 2}, ‖ψ w‖ ≤ 2 * max B 1 * Real.exp 1 * Real.exp (p ^ 2 / 4) * P ^ p := by
    intro w hw; have hw' : w.re = -θ / 2 := hw; exact gb w hw'.ge (by rw [hw']; linarith)
  have hb : ∀ w ∈ re ⁻¹' {ε}, ‖ψ w‖ ≤ K₁ * 4 ^ e' * Real.exp 1 * Real.exp (e' ^ 2 / 4) * P ^ e' :=
    fun w hw => rb w hw
  have hz : w₀ ∈ verticalClosedStrip (-θ / 2) ε := ⟨h1, h2⟩
  have key := norm_le_interp_of_mem_verticalClosedStrip' hul hz hDC hBd ha hb
  have hψ0 : ‖f w₀ / (w₀ + 1)‖ ≤ ‖ψ w₀‖ := by
    rw [hψ]; simp only
    rw [norm_mul, norm_exp_sq, ht₀, sub_self]
    have : 1 ≤ Real.exp (w₀.re ^ 2 - 0 ^ 2) := Real.one_le_exp (by nlinarith)
    exact le_mul_of_one_le_right (norm_nonneg _) this
  have e1 : w₀.re - -θ / 2 = w₀.re + θ / 2 := by ring
  have e2 : ε - -θ / 2 = ε + θ / 2 := by ring
  rw [e1, e2] at key
  exact hψ0.trans key

end ArtinGaloisProofs.a12_s3a
