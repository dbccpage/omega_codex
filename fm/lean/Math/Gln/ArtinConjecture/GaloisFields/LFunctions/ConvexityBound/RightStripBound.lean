import Gln.ArtinConjecture.GaloisFields.LFunctions.ConvexityBound.LogarithmOnDisc
set_option autoImplicit false
open Complex Metric Set Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s3a
open Complex.HadamardThreeLines

structure Hyp (θ B B' L₀ Q : ℝ) (f : ℂ → ℂ) : Prop where
  Q1 : 1 ≤ Q
  an : AnalyticOnNhd ℂ f {w | -θ < w.re}
  bd : ∀ w : ℂ, -θ / 2 ≤ w.re → ‖f w‖ ≤ B * (Q * (1 + ‖w‖)) ^ B'
  nz : ∀ w : ℂ, 0 < w.re → f w ≠ 0
  rt : ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w | 1 < w.re} ∧ ∀ w : ℂ, 1 < w.re → f w = w * exp (h w) ∧ ‖h w‖ ≤ L₀

theorem re_gt_of_mem_ball {c v : ℂ} {ρ : ℝ} (hv : v ∈ ball c ρ) : c.re - ρ < v.re ∧ v.re < c.re + ρ := by
  have h1 := abs_re_le_norm (v - c)
  have h2 : ‖v - c‖ < ρ := by rw [← dist_eq_norm]; exact hv
  rw [sub_re] at h1
  constructor <;> linarith [le_abs_self (v.re - c.re), neg_abs_le (v.re - c.re)]

theorem cen_re (t₀ : ℝ) : ((3 : ℂ) + t₀ * I).re = 3 := by simp

theorem cen_norm (t₀ : ℝ) : ‖(3 : ℂ) + t₀ * I‖ ≤ 3 + |t₀| := by
  calc ‖(3 : ℂ) + t₀ * I‖ ≤ ‖(3 : ℂ)‖ + ‖(t₀ : ℂ) * I‖ := norm_add_le _ _
    _ = 3 + |t₀| := by simp

theorem loc_log {θ B B' L₀ Q ε : ℝ} {f : ℂ → ℂ} (H : Hyp θ B B' L₀ Q f) (hθ : 0 < θ) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (t₀ : ℝ) :
    ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (ball ((3 : ℂ) + t₀ * I) (3 - ε / 4)) ∧
      (∀ v ∈ ball ((3 : ℂ) + t₀ * I) (3 - ε / 4), exp (Λ v) = f v / v) ∧
      (∀ v ∈ ball ((3 : ℂ) + t₀ * I) 2, ‖Λ v‖ ≤ L₀) := by
  set c : ℂ := (3 : ℂ) + t₀ * I with hcdef
  obtain ⟨h, hhd, hh⟩ := H.rt
  have hre : ∀ v ∈ ball c (3 - ε / 4), ε / 4 < v.re := by
    intro v hv; have := (re_gt_of_mem_ball hv).1; rw [cen_re] at this; linarith
  have hsub : ball c (3 - ε / 4) ⊆ {w : ℂ | -θ < w.re} := by
    intro v hv; have := hre v hv; simp only [Set.mem_ofPred_eq]; linarith
  have hne : ∀ v ∈ ball c (3 - ε / 4), v ≠ 0 := by
    intro v hv h0; have := hre v hv; rw [h0, zero_re] at this; linarith
  have hFd : DifferentiableOn ℂ (fun v => f v / v) (ball c (3 - ε / 4)) :=
    (H.an.differentiableOn.mono hsub).div differentiableOn_id hne
  have hF0 : ∀ v ∈ ball c (3 - ε / 4), f v / v ≠ 0 := fun v hv =>
    div_ne_zero (H.nz v (by linarith [hre v hv])) (hne v hv)
  have hc1 : 1 < c.re := by rw [cen_re]; norm_num
  have hc0 : c ≠ 0 := by intro h0; rw [h0, zero_re] at hc1; linarith
  have hℓ : exp (h c) = f c / c := by rw [(hh c hc1).1]; field_simp
  obtain ⟨Λ, hΛd, hΛc, hΛe⟩ := exists_log_ball hFd hF0 (h c) hℓ (by linarith)
  refine ⟨Λ, hΛd, hΛe, ?_⟩
  have h2 : ball c 2 ⊆ ball c (3 - ε / 4) := ball_subset_ball (by linarith)
  have h2r : ∀ v ∈ ball c 2, 1 < v.re := by
    intro v hv; have := (re_gt_of_mem_ball hv).1; rw [cen_re] at this; linarith
  have hhd2 : DifferentiableOn ℂ h (ball c 2) := hhd.mono (fun v hv => h2r v hv)
  have heq := log_unique (hΛd.mono h2) hhd2 (fun v hv => by
      rw [hΛe v (h2 hv), (hh v (h2r v hv)).1]
      have : v ≠ 0 := hne v (h2 hv)
      field_simp) hΛc (by norm_num)
  intro v hv
  rw [heq v hv]; exact (hh v (h2r v hv)).2

theorem borelCaratheodory_bound_closedBall {θ B B' L₀ Q ε : ℝ} {f : ℂ → ℂ} (H : Hyp θ B B' L₀ Q f) (hθ : 0 < θ) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (t₀ : ℝ) {Λ : ℂ → ℂ}
    (hΛd : DifferentiableOn ℂ Λ (ball ((3 : ℂ) + t₀ * I) (3 - ε / 4)))
    (hΛe : ∀ v ∈ ball ((3 : ℂ) + t₀ * I) (3 - ε / 4), exp (Λ v) = f v / v)
    (hΛ2 : ∀ v ∈ ball ((3 : ℂ) + t₀ * I) 2, ‖Λ v‖ ≤ L₀) :
    ∀ v ∈ closedBall ((3 : ℂ) + t₀ * I) (3 - ε / 2), ‖Λ v‖ ≤
      24 * (Real.log (max (4 * B / ε) 1) + max B' 0 * Real.log (Q * (7 + |t₀|)) + 1 + L₀) / ε := by
  set c : ℂ := (3 : ℂ) + t₀ * I with hcdef
  set Y : ℝ := Q * (7 + |t₀|) with hYdef
  set M : ℝ := Real.log (max (4 * B / ε) 1) + max B' 0 * Real.log Y + 1 with hMdef
  have hQ := H.Q1
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hQ (by linarith [abs_nonneg t₀])
  have hM : 0 < M := by
    have h1 := Real.log_nonneg (le_max_right (4 * B / ε) 1)
    have h2 := mul_nonneg (le_max_right B' 0) (Real.log_nonneg hY)
    linarith
  have hL₀ : 0 ≤ L₀ := le_trans (norm_nonneg _) (hΛ2 c (mem_ball_self two_pos))
  have hreM : ∀ u ∈ ball c (3 - ε / 4), (Λ u).re ≤ M := by
    intro u hu
    have hu4 : ε / 4 < u.re := by have := (re_gt_of_mem_ball hu).1; rw [cen_re] at this; linarith
    have hfu : ‖f u‖ ≤ B * (Q * (1 + ‖u‖)) ^ B' := H.bd u (by linarith)
    have hfu0 : 0 < ‖f u‖ := norm_pos_iff.mpr (H.nz u (by linarith))
    have hX1 : 1 ≤ Q * (1 + ‖u‖) := one_le_mul_of_one_le_of_one_le hQ (by linarith [norm_nonneg u])
    have huc : ‖u - c‖ < 3 - ε / 4 := by rw [← dist_eq_norm]; exact hu
    have hnu : ‖u‖ ≤ 6 + |t₀| := by
      have e : u = c + (u - c) := by ring
      calc ‖u‖ = ‖c + (u - c)‖ := by rw [← e]
        _ ≤ ‖c‖ + ‖u - c‖ := norm_add_le _ _
        _ ≤ 6 + |t₀| := by linarith [cen_norm t₀]
    have hXY : Q * (1 + ‖u‖) ≤ Y := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hpow : (Q * (1 + ‖u‖)) ^ B' ≤ Y ^ (max B' 0) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _))
        (Real.rpow_le_rpow (by linarith) hXY (le_max_right _ _))
    have hBpos : 0 < B := by
      by_contra hB; replace hB : B ≤ 0 := not_lt.mp hB
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ Q * (1 + ‖u‖) by linarith) B'
      nlinarith
    have hnu4 : ε / 4 < ‖u‖ := lt_of_lt_of_le hu4 (re_le_norm u)
    have hYp : 0 ≤ Y ^ (max B' 0) := Real.rpow_nonneg (by linarith) _
    have hFu : ‖f u / u‖ ≤ max (4 * B / ε) 1 * Y ^ (max B' 0) := by
      rw [norm_div]
      calc ‖f u‖ / ‖u‖ ≤ ‖f u‖ / (ε / 4) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hnu4.le
        _ ≤ B * Y ^ (max B' 0) / (ε / 4) := by
            gcongr; exact hfu.trans (mul_le_mul_of_nonneg_left hpow hBpos.le)
        _ = 4 * B / ε * Y ^ (max B' 0) := by field_simp
        _ ≤ max (4 * B / ε) 1 * Y ^ (max B' 0) := mul_le_mul_of_nonneg_right (le_max_left _ _) hYp
    have hu0 : u ≠ 0 := by intro h0; rw [h0, zero_re] at hu4; linarith
    have hre : (Λ u).re = Real.log ‖f u / u‖ := by rw [← hΛe u hu, Complex.norm_exp, Real.log_exp]
    rw [hre]
    have hmax : 0 < max (4 * B / ε) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hYpp : 0 < Y ^ (max B' 0) := Real.rpow_pos_of_pos (by linarith) _
    calc Real.log ‖f u / u‖ ≤ Real.log (max (4 * B / ε) 1 * Y ^ (max B' 0)) :=
          Real.log_le_log (norm_pos_iff.mpr (div_ne_zero (H.nz u (by linarith)) hu0)) hFu
      _ = Real.log (max (4 * B / ε) 1) + max B' 0 * Real.log Y := by
          rw [Real.log_mul hmax.ne' hYpp.ne', Real.log_rpow (by linarith)]
      _ ≤ M := by rw [hMdef]; linarith
  intro v hv
  have hρ : 0 < 3 - ε / 4 := by linarith
  have hmaps : ∀ u ∈ ball (0 : ℂ) (3 - ε / 4), c + u ∈ ball c (3 - ε / 4) := by
    intro u hu; rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rwa [mem_ball_zero_iff] at hu
  have hGd : DifferentiableOn ℂ (fun u => Λ (c + u)) (ball 0 (3 - ε / 4)) :=
    hΛd.comp (differentiableOn_const c |>.add differentiableOn_id) (fun u hu => hmaps u hu)
  have hGM : MapsTo (fun u => Λ (c + u)) (ball 0 (3 - ε / 4)) {z | z.re ≤ M} :=
    fun u hu => hreM (c + u) (hmaps u hu)
  have hvc : ‖v - c‖ ≤ 3 - ε / 2 := by rw [← dist_eq_norm]; exact hv
  have hu : v - c ∈ ball (0 : ℂ) (3 - ε / 4) := by rw [mem_ball_zero_iff]; linarith
  have bc := Complex.borelCaratheodory hM hGd hGM hρ hu
  have e1 : c + (v - c) = v := by ring
  simp only [e1, add_zero] at bc
  have hc0 : ‖Λ c‖ ≤ L₀ := hΛ2 c (mem_ball_self two_pos)
  set r := ‖v - c‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hd : ε / 4 ≤ 3 - ε / 4 - r := by linarith
  have hdp : 0 < 3 - ε / 4 - r := by linarith
  have t1 : 2 * M * r / (3 - ε / 4 - r) ≤ 24 * M / ε := by
    rw [div_le_iff₀ hdp]
    have hk : 24 * M / ε * (ε / 4) = 6 * M := by field_simp; ring
    have := mul_le_mul_of_nonneg_left hd (show 0 ≤ 24 * M / ε by positivity)
    nlinarith
  have t2 : ‖Λ c‖ * (3 - ε / 4 + r) / (3 - ε / 4 - r) ≤ 24 * L₀ / ε := by
    rw [div_le_iff₀ hdp]
    have hk : 24 * L₀ / ε * (ε / 4) = 6 * L₀ := by field_simp; ring
    have := mul_le_mul_of_nonneg_left hd (show 0 ≤ 24 * L₀ / ε by positivity)
    have h6 : 3 - ε / 4 + r ≤ 6 := by linarith
    nlinarith [norm_nonneg (Λ c), mul_le_mul hc0 h6 (by linarith) hL₀]
  have : 24 * (M + L₀) / ε = 24 * M / ε + 24 * L₀ / ε := by ring
  rw [hMdef] at t1 this ⊢
  linarith

theorem norm_le_threeCircles {ε L₀ M₃ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (t₀ : ℝ) {Λ : ℂ → ℂ}
    (hΛd : DifferentiableOn ℂ Λ (ball ((3 : ℂ) + t₀ * I) (3 - ε / 4)))
    (hΛ2 : ∀ v ∈ ball ((3 : ℂ) + t₀ * I) 2, ‖Λ v‖ ≤ L₀)
    (hMB : ∀ v ∈ closedBall ((3 : ℂ) + t₀ * I) (3 - ε / 2), ‖Λ v‖ ≤ M₃)
    (w : ℂ) (hw1 : ε ≤ w.re) (hw2 : w.re ≤ 1 / 2) (ht : w.im = t₀) :
    ‖Λ w‖ ≤ (max L₀ 1) ^ (1 - Real.log (3 - w.re) / Real.log (3 - ε / 2)) *
      M₃ ^ (Real.log (3 - w.re) / Real.log (3 - ε / 2)) := by
  set c : ℂ := (3 : ℂ) + t₀ * I with hcdef
  set u : ℝ := Real.log (3 - ε / 2) with hudef
  have hu : 0 < u := Real.log_pos (by linarith)
  have hball : ∀ s ∈ verticalClosedStrip 0 u, c - exp s ∈ closedBall c (3 - ε / 2) := by
    intro s hs
    have hs' : s.re ∈ Icc 0 u := hs
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_exp]
    calc Real.exp s.re ≤ Real.exp u := Real.exp_le_exp.mpr hs'.2
      _ = 3 - ε / 2 := Real.exp_log (by linarith)
  have hcl : closedBall c (3 - ε / 2) ⊆ ball c (3 - ε / 4) := closedBall_subset_ball (by linarith)
  have hD : DifferentiableOn ℂ (fun s => Λ (c - exp s)) (verticalClosedStrip 0 u) := by
    intro s hs
    have hin := hcl (hball s hs)
    exact ((hΛd.differentiableAt (isOpen_ball.mem_nhds hin)).comp s
      ((differentiableAt_const c).sub Complex.differentiable_exp.differentiableAt)).differentiableWithinAt
  have hsub : verticalStrip 0 u ⊆ verticalClosedStrip 0 u := preimage_mono Ioo_subset_Icc_self
  have hDC : DiffContOnCl ℂ (fun s => Λ (c - exp s)) (verticalStrip 0 u) :=
    ⟨hD.mono hsub, hD.continuousOn.mono (closure_minimal hsub (isClosed_Icc.preimage continuous_re))⟩
  have hBd : BddAbove ((norm ∘ fun s => Λ (c - exp s)) '' verticalClosedStrip 0 u) :=
    ⟨M₃, by rintro _ ⟨s, hs, rfl⟩; exact hMB _ (hball s hs)⟩
  have ha : ∀ s ∈ re ⁻¹' {0}, ‖(fun s => Λ (c - exp s)) s‖ ≤ max L₀ 1 := by
    intro s hs
    have hs' : s.re = 0 := hs
    have : c - exp s ∈ ball c 2 := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_exp, hs', Real.exp_zero]; norm_num
    exact (hΛ2 _ this).trans (le_max_left _ _)
  have hb : ∀ s ∈ re ⁻¹' {u}, ‖(fun s => Λ (c - exp s)) s‖ ≤ M₃ := by
    intro s hs
    have hs' : s.re = u := hs
    exact hMB _ (hball s (show s.re ∈ Icc 0 u from ⟨by rw [hs']; exact hu.le, by rw [hs']⟩))
  have hx : 1 ≤ 3 - w.re := by linarith
  have hz : ((Real.log (3 - w.re) : ℝ) : ℂ) ∈ verticalClosedStrip 0 u := by
    show (((Real.log (3 - w.re) : ℝ) : ℂ)).re ∈ Icc 0 u
    rw [ofReal_re]
    exact ⟨Real.log_nonneg hx, Real.log_le_log (by linarith) (by linarith)⟩
  have key := norm_le_interp_of_mem_verticalClosedStrip' hu hz hDC hBd ha hb
  have hw : c - exp ((Real.log (3 - w.re) : ℝ) : ℂ) = w := by
    rw [← Complex.ofReal_exp, Real.exp_log (by linarith)]
    apply Complex.ext <;> simp [hcdef, ht]
  simp only [hw, ofReal_re, sub_zero] at key
  exact key

theorem norm_le_conductor_rpow_on_right_strip (θ B B' L₀ ε e' : ℝ) (hθ : 0 < θ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (he' : 0 < e') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Q : ℝ) (f : ℂ → ℂ), Hyp θ B B' L₀ Q f → ∀ w : ℂ, ε ≤ w.re → w.re ≤ 1 / 2 →
      ‖f w‖ ≤ K * ‖w‖ * (Q * (7 + |w.im|)) ^ e' := by
  set α := Real.log (3 - ε) / Real.log (3 - ε / 2) with hαdef
  have hl2 : 0 < Real.log (3 - ε / 2) := Real.log_pos (by linarith)
  have hα0 : 0 ≤ α := div_nonneg (Real.log_nonneg (by linarith)) hl2.le
  have hα1 : α < 1 := by
    rw [hαdef, div_lt_one hl2]; exact Real.log_lt_log (by linarith) (by linarith)
  set L₁ := max L₀ 1 with hL₁
  have hL₁1 : 1 ≤ L₁ := le_max_right _ _
  set b := 24 * max B' 0 / ε with hbdef
  have hb0 : 0 ≤ b := by positivity
  set m := Real.log (max (4 * B / ε) 1) with hmdef
  have hm0 : 0 ≤ m := Real.log_nonneg (le_max_right _ _)
  set a := 24 * (m + 1 + L₁) / ε + 1 with hadef
  have ha1 : 1 ≤ a := by have : 0 ≤ 24 * (m + 1 + L₁) / ε := by positivity
                         linarith
  set δ := e' / (L₁ * (b + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨C, hC0, hC⟩ := rpow_le_mul_add_const α hα0 hα1 δ hδ
  refine ⟨Real.exp (L₁ * (δ * a + C)), (Real.exp_pos _).le, ?_⟩
  intro Q f H w hw1 hw2
  obtain ⟨Λ, hΛd, hΛe, hΛ2⟩ := loc_log H hθ hε hε1 w.im
  have hMB := borelCaratheodory_bound_closedBall H hθ hε hε1 w.im hΛd hΛe hΛ2
  have htl := norm_le_threeCircles hε hε1 w.im hΛd hΛ2 hMB w hw1 hw2 rfl
  have hL₀ : 0 ≤ L₀ := le_trans (norm_nonneg _) (hΛ2 _ (mem_ball_self two_pos))
  set Y := Q * (7 + |w.im|) with hYdef
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le H.Q1 (by linarith [abs_nonneg w.im])
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY
  set M₃ := 24 * (m + max B' 0 * Real.log Y + 1 + L₀) / ε with hM₃
  have hM₃0 : 0 ≤ M₃ := by
    have := mul_nonneg (le_max_right B' 0) hlY
    positivity
  set τ := Real.log (3 - w.re) / Real.log (3 - ε / 2) with hτdef
  have hτ0 : 0 ≤ τ := div_nonneg (Real.log_nonneg (by linarith)) hl2.le
  have hτα : τ ≤ α := div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) hl2.le
  have e1 : L₁ ^ (1 - τ) ≤ L₁ := by
    calc L₁ ^ (1 - τ) ≤ L₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL₁1 (by linarith)
      _ = L₁ := Real.rpow_one _
  have e2 : M₃ ^ τ ≤ (max M₃ 1) ^ α :=
    le_trans (Real.rpow_le_rpow hM₃0 (le_max_left _ _) hτ0)
      (Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hτα)
  have e3 := hC (max M₃ 1) (le_trans zero_le_one (le_max_right _ _))
  have e4 : max M₃ 1 ≤ a + b * Real.log Y := by
    have hbl : 0 ≤ b * Real.log Y := mul_nonneg hb0 hlY
    apply max_le _ (by linarith)
    have : M₃ = 24 * (m + 1 + L₀) / ε + b * Real.log Y := by rw [hM₃, hbdef]; ring
    rw [this, hadef]
    have : 24 * (m + 1 + L₀) / ε ≤ 24 * (m + 1 + L₁) / ε := by
      gcongr; exact le_max_left _ _
    linarith
  have hMpow : 0 ≤ M₃ ^ τ := Real.rpow_nonneg hM₃0 _
  have hΛw : ‖Λ w‖ ≤ L₁ * (δ * a + C) + e' * Real.log Y := by
    have hLb : L₁ * δ * b ≤ e' := by
      rw [hδdef]
      have hb1 : 0 < b + 1 := by linarith
      have : L₁ * (e' / (L₁ * (b + 1))) * b = e' * (b / (b + 1)) := by field_simp
      rw [this]
      have : b / (b + 1) ≤ 1 := (div_le_one hb1).mpr (by linarith)
      nlinarith
    have hL1p : 0 < L₁ := by linarith
    calc ‖Λ w‖ ≤ L₁ ^ (1 - τ) * M₃ ^ τ := htl
      _ ≤ L₁ * (max M₃ 1) ^ α := mul_le_mul e1 e2 hMpow (by linarith)
      _ ≤ L₁ * (δ * (a + b * Real.log Y) + C) := by
          apply mul_le_mul_of_nonneg_left _ hL1p.le
          have := mul_le_mul_of_nonneg_left e4 hδ.le
          linarith
      _ = L₁ * (δ * a + C) + (L₁ * δ * b) * Real.log Y := by ring
      _ ≤ L₁ * (δ * a + C) + e' * Real.log Y := by gcongr
  have hw0 : w ≠ 0 := by intro h0; rw [h0, zero_re] at hw1; linarith
  have hwin : w ∈ ball ((3 : ℂ) + w.im * I) (3 - ε / 4) := by
    rw [mem_ball, dist_eq_norm]
    have : w - ((3 : ℂ) + w.im * I) = ((w.re - 3 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hFw : ‖f w / w‖ ≤ Real.exp (L₁ * (δ * a + C)) * Y ^ e' := by
    rw [← hΛe w hwin, Complex.norm_exp, Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := re_le_norm (Λ w)
    nlinarith
  have : ‖f w‖ = ‖w‖ * ‖f w / w‖ := by
    rw [norm_div]; field_simp [norm_ne_zero_iff.mpr hw0]
  rw [this]
  calc ‖w‖ * ‖f w / w‖ ≤ ‖w‖ * (Real.exp (L₁ * (δ * a + C)) * Y ^ e') :=
        mul_le_mul_of_nonneg_left hFw (norm_nonneg _)
    _ = Real.exp (L₁ * (δ * a + C)) * ‖w‖ * Y ^ e' := by ring

end ArtinGaloisProofs.a12_s3a
