import Mathlib
set_option autoImplicit false
open Complex Metric Set
noncomputable section
namespace ArtinGaloisProofs.a12_ht

theorem exists_log {G : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hG : DifferentiableOn ℂ G (ball c r))
    (h0 : ∀ z ∈ ball c r, G z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ (∀ z ∈ ball c r, exp (h z) = G z) ∧ h c = log (G c) := by
  obtain ⟨g, hg⟩ := ((hG.deriv isOpen_ball).div hG h0).isExactOn_ball
  have hc := mem_ball_self hr (x := c)
  refine ⟨fun z => g z - g c + log (G c), fun z hz => ?_, fun z hz => ?_, by simp⟩
  · exact (((hg z hz).sub_const _).add_const _).differentiableAt.differentiableWithinAt
  · have hd : ∀ w ∈ ball c r, HasDerivAt (fun u => G u * exp (-g u)) 0 w := fun w hw => by
      have h1 : HasDerivAt (fun u => G u * exp (-g u)) _ w :=
        (hG.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.mul (hg w hw).neg.cexp
      refine h1.congr_deriv ?_
      have := h0 w hw
      simp only [Pi.div_apply, Pi.neg_apply]
      field_simp
      ring
    obtain ⟨a, ha⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero (isPreconnected_ball (x := c) (r := r))
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hd w hw).deriv)
    have e1 := ha z hz
    have e2 := ha c hc
    simp only [exp_neg] at e1 e2
    rw [exp_add, exp_sub, exp_log (h0 c hc)]
    have n1 := exp_ne_zero (g z)
    have n2 := exp_ne_zero (g c)
    field_simp at e1 e2 ⊢
    rw [e1, e2]
    ring

theorem three_circles {φ : ℂ → ℂ} {R r₁ r₃ a b : ℝ} {z : ℂ} (h1 : 0 < r₁) (h13 : r₁ < r₃) (h3R : r₃ < R)
    (hφ : DifferentiableOn ℂ φ (ball 0 R)) (hz : r₁ ≤ ‖z‖) (hz3 : ‖z‖ ≤ r₃)
    (hab : ∀ w, ‖w‖ ≤ r₁ → ‖φ w‖ ≤ a) (hb : ∀ w, ‖w‖ ≤ r₃ → ‖φ w‖ ≤ b) :
    ‖φ z‖ ≤ a ^ (1 - Real.log (‖z‖ / r₁) / Real.log (r₃ / r₁)) *
      b ^ (Real.log (‖z‖ / r₁) / Real.log (r₃ / r₁)) := by
  have h3 : 0 < r₃ := h1.trans h13
  have hz0 : z ≠ 0 := fun e => by rw [e, norm_zero] at hz; linarith
  have hzp : 0 < ‖z‖ := h1.trans_le hz
  have hu : ∀ w : ℂ, w.re ≤ Real.log r₃ → ‖exp w‖ ≤ r₃ := fun w hw => by
    rw [norm_exp]
    exact (Real.exp_le_exp.2 hw).trans (Real.exp_log h3).le
  have hd : DifferentiableOn ℂ (fun w => φ (exp w)) {w | w.re ≤ Real.log r₃} :=
    hφ.comp differentiable_exp.differentiableOn fun w hw => mem_ball_zero_iff.2 ((hu w hw).trans_lt h3R)
  have hcl : closure (HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₃)) ⊆ {w | w.re ≤ Real.log r₃} :=
    closure_minimal (fun w hw => le_of_lt hw.2) (isClosed_le continuous_re continuous_const)
  have hm : log z ∈ HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₃) := by
    show (log z).re ∈ Icc _ _
    rw [log_re]
    exact ⟨Real.log_le_log h1 hz, Real.log_le_log hzp hz3⟩
  have key := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := fun w => φ (exp w)) (a := a) (b := b)
    (Real.log_lt_log h1 h13) hm (hd.mono hcl).diffContOnCl
    ⟨b, by rintro _ ⟨w, hw, rfl⟩; exact hb _ (hu w hw.2)⟩
    (fun w hw => hab _ (by rw [norm_exp, show w.re = _ from hw, Real.exp_log h1]))
    (fun w hw => hb _ (hu w (le_of_eq hw)))
  rw [log_re] at key
  simp only [exp_log hz0] at key
  rwa [Real.log_div hzp.ne' h1.ne', Real.log_div h3.ne' h1.ne']

theorem rpow_small {t a η : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) (ha : 0 < a) (hη : 0 < η) :
    ∃ K, 0 ≤ K ∧ ∀ b, 0 ≤ b → a ^ (1 - t) * b ^ t ≤ K + η * b := by
  have h1 : 0 < 1 - t := by linarith
  refine ⟨a * η ^ (-t / (1 - t)), by positivity, fun b hb => ?_⟩
  have key := Real.geom_mean_le_arith_mean2_weighted h1.le ht0 (p₁ := a * η ^ (-t / (1 - t))) (p₂ := η * b)
    (by positivity) (by positivity) (by ring)
  have e : (a * η ^ (-t / (1 - t))) ^ (1 - t) * (η * b) ^ t = a ^ (1 - t) * b ^ t := by
    rw [Real.mul_rpow ha.le (by positivity), Real.mul_rpow hη.le hb, ← Real.rpow_mul hη.le,
      div_mul_cancel₀ _ h1.ne']
    rw [show a ^ (1 - t) * η ^ (-t) * (η ^ t * b ^ t) = a ^ (1 - t) * b ^ t * (η ^ (-t) * η ^ t) by ring,
      ← Real.rpow_add hη, neg_add_cancel, Real.rpow_zero, mul_one]
  rw [e] at key
  have k1 : 0 ≤ a * η ^ (-t / (1 - t)) := by positivity
  have k2 : 0 ≤ η * b := by positivity
  nlinarith

theorem strip_mem {y : ℝ} {z : ℂ} (hz : ‖z‖ < 2) :
    1 < (3 + (y : ℂ) * I + z).re ∧ (3 + (y : ℂ) * I + z).re < 5 ∧ |(3 + (y : ℂ) * I + z).im| ≤ |y| + 2 := by
  have h1 := abs_le.1 ((abs_re_le_norm z).trans hz.le)
  have h1' := abs_lt.1 ((abs_re_le_norm z).trans_lt hz)
  have h2 := (abs_im_le_norm z).trans hz.le
  refine ⟨?_, ?_, ?_⟩ <;> simp
  · linarith
  · linarith
  · linarith [abs_add_le y z.im]

set_option maxHeartbeats 800000 in
theorem edge (C c M : ℝ) (hC : 0 ≤ C) (hc : 1 ≤ c) (hM : 1 ≤ M) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) :
    ∃ K, 1 ≤ K ∧ ∀ (G : ℂ → ℂ) (P : ℝ), 1 ≤ P → DifferentiableOn ℂ G {s | -1 < s.re} →
      (∀ s : ℂ, 1 < s.re → G s ≠ 0) → (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ‖G s‖ ≤ c * (P * (1 + |s.im|)) ^ C) →
      (∀ s : ℂ, 2 ≤ s.re → ‖G s‖ ≤ M ∧ M⁻¹ ≤ ‖G s‖) → ∀ s : ℂ, 1 + ε ≤ s.re → s.re ≤ 2 →
      ‖G s‖ ≤ K * (P * (1 + |s.im|)) ^ η := by
  set A := max (Real.log (c * 3 ^ C)) (Real.log M) + 1 with hA
  set m := Real.log M + Real.pi with hm
  have hlM := Real.log_nonneg hM
  have hm0 : 0 < m := by positivity
  have hA1 : 1 ≤ A := by linarith [le_max_right (Real.log (c * 3 ^ C)) (Real.log M)]
  set a := 5 * m + 2 with ha
  set B := (2 * (A + C) + 4 * m) * 2 / (ε / 2) + a with hB
  have hB0 : a ≤ B := by
    rw [hB]
    have : 0 ≤ (2 * (A + C) + 4 * m) * 2 / (ε / 2) := by positivity
    linarith
  set t₀ := Real.log ((2 - ε) / (1 / 2)) / Real.log ((2 - ε / 2) / (1 / 2)) with ht₀
  have hden : 0 < Real.log ((2 - ε / 2) / (1 / 2)) := Real.log_pos (by rw [lt_div_iff₀] <;> linarith)
  have ht0 : 0 ≤ t₀ := div_nonneg (Real.log_nonneg (by rw [le_div_iff₀] <;> linarith)) hden.le
  have ht1 : t₀ < 1 := by
    rw [ht₀, div_lt_one hden]
    exact Real.log_lt_log (div_pos (by linarith) (by norm_num)) (by linarith)
  obtain ⟨K₁, hK₁, hK₁'⟩ := rpow_small ht0 ht1 (show 0 < a by positivity) (show 0 < η / B by positivity)
  refine ⟨Real.exp (K₁ + η), Real.one_le_exp (by positivity), fun G P hP hG h0 hup hM' s hs1 hs2 => ?_⟩
  set X := P * (1 + |s.im|) with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hP (by linarith [abs_nonneg s.im])
  have hL := Real.log_nonneg hX1
  set c₀ : ℂ := 3 + (s.im : ℂ) * I with hc₀
  have hsub : ∀ z ∈ ball c₀ 2, 1 < z.re ∧ z.re < 5 ∧ |z.im| ≤ |s.im| + 2 := fun z hz => by
    simpa [c₀] using strip_mem (y := s.im) (z := z - c₀) (mem_ball_iff_norm.1 hz)
  obtain ⟨h, hd, he, hh⟩ := exists_log two_pos
    (hG.mono fun z hz => show -1 < z.re by linarith [(hsub z hz).1]) fun z hz => h0 z (hsub z hz).1
  set φ : ℂ → ℂ := fun z => h (c₀ + z) with hφ
  have hin : ∀ {r : ℝ}, r ≤ 2 → ∀ z ∈ ball (0 : ℂ) r, c₀ + z ∈ ball c₀ 2 := fun hr z hz => by
    simpa [mem_ball_iff_norm] using (mem_ball_zero_iff.1 hz).trans_le hr
  have hφd : DifferentiableOn ℂ φ (ball 0 2) := hd.comp (by fun_prop) (hin le_rfl)
  have hre : ∀ z ∈ ball (0 : ℂ) 2, (φ z).re = Real.log ‖G (c₀ + z)‖ := fun z hz => by
    rw [← he _ (hin le_rfl z hz), norm_exp, Real.log_exp]
  have hφ0 : ‖φ 0‖ ≤ m := by
    simp only [φ, add_zero, hh]
    refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · rw [log_re]
      obtain ⟨u1, u2⟩ := hM' c₀ (by simp [c₀]; norm_num)
      have hp : 0 < ‖G c₀‖ := lt_of_lt_of_le (by positivity) u2
      rw [abs_le]
      exact ⟨by rw [← Real.log_inv]; exact Real.log_le_log (by positivity) u2, Real.log_le_log hp u1⟩
    · rw [log_im]
      exact abs_arg_le_pi _
  have hpos : ∀ z ∈ ball (0 : ℂ) 2, 0 < ‖G (c₀ + z)‖ := fun z hz =>
    norm_pos_iff.2 (h0 _ (hsub _ (hin le_rfl z hz)).1)
  have small : ∀ w, ‖w‖ ≤ 1 / 2 → ‖φ w‖ ≤ a := fun w hw => by
    have := borelCaratheodory (f := φ) (M := m + 1) (R := 1) (z := w) (by positivity)
      (hφd.mono (ball_subset_ball one_le_two)) (fun z hz => by
        have hz2 := ball_subset_ball one_le_two hz
        show (φ z).re ≤ m + 1
        rw [hre z hz2]
        have h2 : 2 ≤ (c₀ + z).re := by
          have := abs_le.1 ((abs_re_le_norm z).trans (mem_ball_zero_iff.1 hz).le)
          simp [c₀]
          linarith
        linarith [Real.log_le_log (hpos z hz2) (hM' _ h2).1, Real.pi_pos])
      one_pos (mem_ball_zero_iff.2 (by linarith))
    have n0 := norm_nonneg w
    have q1 : 2 * (m + 1) * ‖w‖ / (1 - ‖w‖) ≤ 2 * (m + 1) * (1 / 2) / (1 / 2) :=
      div_le_div₀ (by positivity) (by gcongr) (by norm_num) (by linarith)
    have q2 : ‖φ 0‖ * (1 + ‖w‖) / (1 - ‖w‖) ≤ m * (3 / 2) / (1 / 2) :=
      div_le_div₀ (by positivity) (mul_le_mul hφ0 (by linarith) (by positivity) hm0.le) (by norm_num) (by linarith)
    rw [ha]
    linarith
  have big : ∀ w, ‖w‖ ≤ 2 - ε / 2 → ‖φ w‖ ≤ B * (Real.log X + 1) := fun w hw => by
    have hbd : ∀ z ∈ ball (0 : ℂ) 2, (φ z).re ≤ (A + C) * (Real.log X + 1) := fun z hz => by
      rw [hre z hz]
      obtain ⟨z1, -, z3⟩ := hsub _ (hin le_rfl z hz)
      rcases le_total 2 (c₀ + z).re with h2 | h2
      · refine (Real.log_le_log (hpos z hz) (hM' _ h2).1).trans ?_
        have := le_max_right (Real.log (c * 3 ^ C)) (Real.log M)
        nlinarith
      · have hy : P * (1 + |(c₀ + z).im|) ≤ 3 * X := by
          rw [hX]; nlinarith [abs_nonneg s.im]
        have hb := (hup _ (by linarith) h2).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hy hC) (by linarith))
        refine (Real.log_le_log (hpos z hz) hb).trans ?_
        rw [Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc, Real.log_mul (by positivity) (by positivity),
          Real.log_rpow (by linarith)]
        have := le_max_left (Real.log (c * 3 ^ C)) (Real.log M)
        nlinarith
    have hw2 : ‖w‖ < 2 := by linarith
    have := borelCaratheodory (f := φ) (M := (A + C) * (Real.log X + 1)) (R := 2) (z := w) (by positivity) hφd hbd
      two_pos (mem_ball_zero_iff.2 hw2)
    refine this.trans ?_
    rw [← add_div, div_le_iff₀ (by linarith)]
    have hBp : 0 ≤ B := by linarith
    calc _ ≤ 2 * ((A + C) * (Real.log X + 1)) * 2 + m * 4 := add_le_add (by gcongr)
          (mul_le_mul hφ0 (by linarith) (by positivity) hm0.le)
      _ ≤ (2 * (A + C) + 4 * m) * 2 * (Real.log X + 1) := by nlinarith
      _ ≤ B * (Real.log X + 1) * (ε / 2) := by
          have q : (2 * (A + C) + 4 * m) * 2 ≤ B * (ε / 2) := by
            rw [hB, add_mul _ a, div_mul_cancel₀ _ (by positivity)]
            linarith [show 0 ≤ a * (ε / 2) by positivity]
          rw [mul_right_comm]
          nlinarith [mul_le_mul_of_nonneg_right q (by linarith : (0 : ℝ) ≤ Real.log X + 1)]
      _ ≤ _ := by gcongr; linarith
  have hz : c₀ + ((s.re : ℂ) - 3) = s := by apply Complex.ext <;> simp [c₀]
  have hn : ‖((s.re : ℂ) - 3)‖ = 3 - s.re := by
    rw [show ((s.re : ℂ) - 3) = ((s.re - 3 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith), neg_sub]
  have key := three_circles (φ := φ) (R := 2) (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (1 : ℝ) / 2 < 2 - ε / 2)
    (by linarith) hφd (by rw [hn]; linarith) (by rw [hn]; linarith) small big
  rw [hn] at key
  set t := Real.log ((3 - s.re) / (1 / 2)) / Real.log ((2 - ε / 2) / (1 / 2))
  have htt : t ≤ t₀ := div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) (by norm_num))
    (div_le_div_of_nonneg_right (by linarith) (by norm_num))) hden.le
  have hab : a ≤ B * (Real.log X + 1) := by nlinarith
  have ha0 : 0 < a := by positivity
  have mono : a ^ (1 - t) * (B * (Real.log X + 1)) ^ t ≤ a ^ (1 - t₀) * (B * (Real.log X + 1)) ^ t₀ := by
    have e : ∀ u : ℝ, a ^ (1 - u) * (B * (Real.log X + 1)) ^ u = a * (B * (Real.log X + 1) / a) ^ u := fun u => by
      rw [Real.rpow_sub ha0, Real.rpow_one, Real.div_rpow (by linarith) ha0.le]; ring
    rw [e, e]
    gcongr
    rwa [one_le_div ha0]
  have fin := (key.trans mono).trans (hK₁' _ (by linarith))
  rw [← mul_assoc, div_mul_cancel₀ _ (by linarith : B ≠ 0)] at fin
  have hfs : G s = exp (φ ((s.re : ℂ) - 3)) := by
    have hmem : ((s.re : ℂ) - 3) ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.2 (by rw [hn]; linarith)
    simp only [φ]
    rw [he _ (hin le_rfl _ hmem), hz]
  rw [hfs, norm_exp, Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
  refine Real.exp_le_exp.2 ((re_le_norm _).trans (fin.trans ?_))
  linarith

theorem gauss (a v : ℝ) (ha : 0 ≤ a) : (1 + |v|) ^ a * Real.exp (-v ^ 2) ≤ Real.exp (a ^ 2) := by
  have h : (1 + |v|) ^ a ≤ Real.exp (|v| * a) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp |v|]) ha
  refine (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (|v| - a), sq_abs v, abs_nonneg v])

theorem core (C c M : ℝ) (hC : 0 ≤ C) (hc : 1 ≤ c) (hM : 1 ≤ M) {e : ℝ} (he : 0 < e) :
    ∃ K, 1 ≤ K ∧ ∀ (G : ℂ → ℂ) (P : ℝ), 1 ≤ P → DifferentiableOn ℂ G {s | -1 < s.re} →
      (∀ s : ℂ, 1 < s.re → G s ≠ 0) → (∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 → ‖G s‖ ≤ c * (P * (1 + |s.im|)) ^ C) →
      (∀ s : ℂ, 2 ≤ s.re → ‖G s‖ ≤ M ∧ M⁻¹ ≤ ‖G s‖) → ∀ s : ℂ, 1 / 2 ≤ s.re →
      ‖G s‖ ≤ K * (P * (1 + |s.im|)) ^ (C * max (1 - s.re) 0 + e) := by
  set ε := min 1 (e / (2 * (C + 1))) with hε
  have hε0 : 0 < ε := by positivity
  have hεC : ε * (C + 1) ≤ e / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans (le_of_eq ?_)
    field_simp
  obtain ⟨K₁, hK₁, hedge⟩ := edge C c M hC hc hM hε0 (min_le_left _ _) (half_pos he)
  set U := Real.exp 4 * Real.exp ((C + e) ^ 2) * (c + K₁ + M) with hU
  have hU1 : c + K₁ + M ≤ U := by
    refine le_mul_of_one_le_left (by linarith) ?_
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (Real.one_le_exp (sq_nonneg _))
  refine ⟨U, by linarith, fun G P hP hG h0 hup hM' s hs => ?_⟩
  set X := P * (1 + |s.im|) with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hP (by linarith [abs_nonneg s.im])
  have hmax : 0 ≤ C * max (1 - s.re) 0 := mul_nonneg hC (le_max_right _ _)
  rcases le_total 2 s.re with h2 | h2
  · exact (hM' s h2).1.trans ((le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hX1 (by linarith))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)))
  rcases le_total (1 + ε) s.re with h1 | h1
  · exact (hedge G P hP hG h0 hup hM' s h1 h2).trans (mul_le_mul (by linarith)
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (Real.rpow_nonneg (by linarith) _) (by linarith))
  let F : ℂ → ℂ := fun z => G (z + (s.im : ℂ) * I) * exp ((z - s.re) ^ 2)
  have bd : ∀ (z : ℂ) (κ a : ℝ), 0 ≤ κ → κ ≤ c + K₁ + M → 0 ≤ a → a ≤ C + e → 0 ≤ z.re → z.re ≤ 2 →
      ‖G (z + (s.im : ℂ) * I)‖ ≤ κ * (P * (1 + |z.im + s.im|)) ^ a → ‖F z‖ ≤ U * X ^ a := by
    intro z κ a hκ hκ' ha ha' z0 z2 hz
    have e1 : ((z - s.re) ^ 2).re = (z.re - s.re) ^ 2 - z.im ^ 2 := by simp [sq, mul_re]
    have e2 : P * (1 + |z.im + s.im|) ≤ X * (1 + |z.im|) := by
      rw [hX, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith [abs_add_le z.im s.im, mul_nonneg (abs_nonneg s.im) (abs_nonneg z.im)]
    have e3 : (z.re - s.re) ^ 2 ≤ 4 := by nlinarith
    calc ‖F z‖ ≤ κ * (X * (1 + |z.im|)) ^ a * (Real.exp 4 * Real.exp (-z.im ^ 2)) := by
          rw [norm_mul, norm_exp, e1, ← Real.exp_add]
          refine mul_le_mul (hz.trans ?_) (Real.exp_le_exp.2 (by linarith)) (Real.exp_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) e2 ha) hκ
      _ = κ * Real.exp 4 * ((1 + |z.im|) ^ a * Real.exp (-z.im ^ 2)) * X ^ a := by
          rw [Real.mul_rpow (by linarith) (by positivity)]; ring
      _ ≤ (c + K₁ + M) * Real.exp 4 * Real.exp ((C + e) ^ 2) * X ^ a := by
          gcongr
          exact (gauss a z.im ha).trans (Real.exp_le_exp.2 (by nlinarith))
      _ = U * X ^ a := by rw [hU]; ring
  have all : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 + ε → ‖F z‖ ≤ U * X ^ C := fun z z0 z1 => by
    refine bd z c C (by linarith) (by linarith) hC (by linarith) z0 (by linarith [min_le_left 1 (e / (2 * (C + 1)))]) ?_
    simpa using hup (z + (s.im : ℂ) * I) (by simpa using z0)
      (by simp; linarith [min_le_left 1 (e / (2 * (C + 1)))])
  have hdF : DifferentiableOn ℂ F (closure (HadamardThreeLines.verticalStrip 0 (1 + ε))) := by
    refine DifferentiableOn.mul (hG.comp (by fun_prop) fun z hz => ?_) (by fun_prop)
    have : 0 ≤ z.re := closure_minimal (fun w (hw : w ∈ HadamardThreeLines.verticalStrip 0 (1 + ε)) => le_of_lt hw.1)
      (isClosed_le continuous_const continuous_re) hz
    show -1 < (z + (s.im : ℂ) * I).re
    simp
    linarith
  have key := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := F) (z := (s.re : ℂ))
    (a := U * X ^ C) (b := U * X ^ (e / 2)) (show (0 : ℝ) < 1 + ε by linarith)
    (show ((s.re : ℂ)).re ∈ Icc _ _ by simp; constructor <;> linarith) hdF.diffContOnCl
    ⟨U * X ^ C, by rintro _ ⟨w, hw, rfl⟩; exact all w hw.1 hw.2⟩
    (fun w hw => all w (ge_of_eq hw) (by rw [show w.re = 0 from hw]; linarith))
    (fun w hw => by
      have hw' : w.re = 1 + ε := hw
      refine bd w K₁ (e / 2) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith [min_le_left 1 (e / (2 * (C + 1)))]) ?_
      simpa using hedge G P hP hG h0 hup hM' (w + (s.im : ℂ) * I) (by simp [hw'])
        (by simp [hw']; linarith [min_le_left 1 (e / (2 * (C + 1)))]))
  have eF : F s.re = G s := by simp [F, re_add_im]
  rw [eF, ofReal_re, sub_zero, sub_zero] at key
  set t := s.re / (1 + ε) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; exact h1
  have h1t : 1 - t ≤ max (1 - s.re) 0 + ε := by
    have : t * (1 + ε) = s.re := div_mul_cancel₀ _ (by linarith)
    nlinarith [le_max_left (1 - s.re) 0]
  have hU0 : 0 < U := by linarith
  refine key.trans ?_
  rw [Real.mul_rpow hU0.le (by positivity), Real.mul_rpow hU0.le (by positivity), ← Real.rpow_mul (by linarith),
    ← Real.rpow_mul (by linarith)]
  calc _ = U ^ ((1 - t) + t) * X ^ (C * (1 - t) + e / 2 * t) := by
        rw [Real.rpow_add hU0, Real.rpow_add (by linarith)]; ring
    _ ≤ _ := by
        rw [sub_add_cancel, Real.rpow_one]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 ?_) hU0.le
        nlinarith [mul_le_mul_of_nonneg_left h1t hC]

end ArtinGaloisProofs.a12_ht
