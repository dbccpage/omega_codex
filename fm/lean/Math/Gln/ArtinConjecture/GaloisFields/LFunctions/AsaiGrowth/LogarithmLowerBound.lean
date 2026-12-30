import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.ZeroCount
set_option autoImplicit false
open Complex Metric Filter Topology Set
noncomputable section
namespace ArtinGaloisProofs.a12_as

theorem abs_between (X D a b : ℝ) (hD : 0 ≤ D) (hb : 0 ≤ b) (h1 : D * a ≤ X) (h2 : X ≤ D * b) :
    |X| ≤ D * (|a| + b) := by
  have ha := neg_abs_le a
  have ha' := abs_nonneg a
  rw [abs_le]; constructor
  · have : D * (-|a|) ≤ D * a := mul_le_mul_of_nonneg_left ha hD
    nlinarith
  · have : D * b ≤ D * (|a| + b) := mul_le_mul_of_nonneg_left (by linarith) hD
    linarith

theorem fin_aux (a b c e f : ℝ) (h1 : b ≤ c) (h2 : e ≤ f) : -(a + 4 * c + 5 * f) ≤ -a - (4 * b + 5 * e) := by
  linarith

def zeroCountBound (C L₁ s1n R : ℝ) : ℝ := (Real.log C + C * (s1n + 8 * R) + L₁) / Real.log 2

def loss (C L₁ s1n η ρ₀ R : ℝ) : ℝ :=
  zeroCountBound C L₁ s1n R * Real.log (8 * (zeroCountBound C L₁ s1n R + 1) / ρ₀) +
    4 * (1 + Real.log C + C * (s1n + 3 * R) + zeroCountBound C L₁ s1n R * Real.log (2 * (zeroCountBound C L₁ s1n R + 1))) +
    5 * (L₁ + zeroCountBound C L₁ s1n R * (|Real.log η| + Real.log (4 * R)))

set_option maxHeartbeats 1000000 in
theorem core (M : ℂ → ℂ) (hM : Differentiable ℂ M) (s₁ : ℂ) (h1 : M s₁ ≠ 0) (C : ℝ) (hC : 1 ≤ C)
    (hMb : ∀ z, ‖M z‖ ≤ C * Real.exp (C * ‖z‖)) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hηz : ∀ w ∈ ball s₁ η, M w ≠ 0) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) (hρ₀1 : ρ₀ ≤ 1) (s : ℂ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ₀ ∧ ∀ z ∈ sphere s r,
      0 < ‖M z‖ ∧ -loss C |Real.log ‖M s₁‖| ‖s₁‖ η ρ₀ (‖s - s₁‖ + 2) ≤ Real.log ‖M z‖ := by
  set R := ‖s - s₁‖ + 2 with hRd
  have hR2 : 2 ≤ R := by rw [hRd]; linarith [norm_nonneg (s - s₁)]
  have hR0 : 0 < R := by linarith
  set L₁ := |Real.log ‖M s₁‖| with hL₁
  obtain ⟨S, d, g, hSb, hg, hg0, hfac, hdS, hd1⟩ := factor_ball M hM s₁ h1 s₁ (4 * R) (by linarith)
  set D : ℕ := ∑ a ∈ S, d a with hDd
  set N := zeroCountBound C L₁ ‖s₁‖ R with hNd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC0 : 0 < C := by linarith
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hDN : (D : ℝ) ≤ N := by
    have hB1 : 1 ≤ C * Real.exp (C * (‖s₁‖ + 8 * R)) :=
      one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp (by positivity))
    have hc := count_le M hM s₁ h1 (4 * R) (C * Real.exp (C * (‖s₁‖ + 8 * R))) (by linarith) hB1
      (fun z hz => by
        refine (hMb z).trans ?_
        gcongr
        rw [mem_sphere, dist_eq_norm] at hz
        calc ‖z‖ = ‖(z - s₁) + s₁‖ := by ring_nf
          _ ≤ ‖z - s₁‖ + ‖s₁‖ := norm_add_le _ _
          _ = ‖s₁‖ + 8 * R := by rw [hz]; ring) S d hSb hdS
    refine hc.trans ?_
    rw [hNd, zeroCountBound]
    apply div_le_div_of_nonneg_right _ hlog2.le
    have hM1 : 0 < ‖M s₁‖ := norm_pos_iff.2 h1
    rw [Real.log_div (by positivity) hM1.ne', Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp]
    have := neg_abs_le (Real.log ‖M s₁‖)
    rw [← hL₁] at this
    linarith
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hDN
  have hScard : (S.card : ℝ) ≤ D := by
    have : S.card ≤ D := by
      rw [hDd, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun a ha => hd1 a ha
    exact_mod_cast this
  have hzero : ∀ a ∈ S, M a = 0 := by
    intro a ha
    rw [hfac a (hSb a ha)]
    have : ∏ b ∈ S, (a - b) ^ d b = 0 :=
      Finset.prod_eq_zero ha (by rw [sub_self]; exact zero_pow (by have := hd1 a ha; omega))
    rw [this, zero_mul]
  obtain ⟨r, hr1, hr2, hrgood⟩ := good_radius ρ₀ hρ₀ S s
  set δ : ℝ := min (ρ₀ / (8 * ((D : ℝ) + 1))) 1 with hδd
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  have hδle : δ ≤ ρ₀ / (8 * ((S.card : ℝ) + 1)) :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_left hρ₀.le (by positivity) (by linarith))
  refine ⟨r, by linarith, hr2, fun z hz => ?_⟩
  have hzs : ‖z - s‖ = r := by rw [mem_sphere, dist_eq_norm] at hz; exact hz
  have hzs1 : ‖z - s₁‖ ≤ R - 1 := by
    calc ‖z - s₁‖ = ‖(z - s) + (s - s₁)‖ := by ring_nf
      _ ≤ ‖z - s‖ + ‖s - s₁‖ := norm_add_le _ _
      _ ≤ R - 1 := by rw [hzs, hRd]; linarith
  have hzb : z ∈ ball s₁ (4 * R) := by rw [mem_ball, dist_eq_norm]; linarith
  have hPz : δ ^ D ≤ ‖∏ a ∈ S, (z - a) ^ d a‖ :=
    prod_norm_ge hδ0 (fun a ha => hδle.trans (hrgood a ha z hz))
  obtain ⟨r₁, hr₁1, hr₁2, hr₁good⟩ := good_radius (3 * R) (by linarith) S s₁
  set δ₁ : ℝ := min (3 / (4 * ((D : ℝ) + 1))) 1 with hδ₁d
  have hδ₁0 : 0 < δ₁ := lt_min (by positivity) one_pos
  have hδ₁le : δ₁ ≤ 3 * R / (8 * ((S.card : ℝ) + 1)) := by
    refine (min_le_left _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set Bg := C * Real.exp (C * (‖s₁‖ + 3 * R)) / δ₁ ^ D with hBg
  have hgsph : ∀ w ∈ sphere s₁ r₁, ‖g w‖ ≤ Bg := by
    intro w hw
    have hw' : ‖w - s₁‖ = r₁ := by rw [mem_sphere, dist_eq_norm] at hw; exact hw
    have hwb : w ∈ ball s₁ (4 * R) := by rw [mem_ball, dist_eq_norm]; linarith
    have hP : δ₁ ^ D ≤ ‖∏ a ∈ S, (w - a) ^ d a‖ :=
      prod_norm_ge hδ₁0 (fun a ha => hδ₁le.trans (hr₁good a ha w hw))
    have hPpos : 0 < ‖∏ a ∈ S, (w - a) ^ d a‖ := lt_of_lt_of_le (by positivity) hP
    have hMw := hfac w hwb
    have hnw : ‖w‖ ≤ ‖s₁‖ + 3 * R := by
      calc ‖w‖ = ‖(w - s₁) + s₁‖ := by ring_nf
        _ ≤ ‖w - s₁‖ + ‖s₁‖ := norm_add_le _ _
        _ ≤ ‖s₁‖ + 3 * R := by rw [hw']; linarith
    have hgw : ‖g w‖ = ‖M w‖ / ‖∏ a ∈ S, (w - a) ^ d a‖ := by
      rw [hMw, norm_mul]; field_simp
    rw [hgw, hBg]
    calc ‖M w‖ / ‖∏ a ∈ S, (w - a) ^ d a‖ ≤ C * Real.exp (C * (‖s₁‖ + 3 * R)) / ‖∏ a ∈ S, (w - a) ^ d a‖ := by
          gcongr
          exact (hMb w).trans (by gcongr)
      _ ≤ C * Real.exp (C * (‖s₁‖ + 3 * R)) / δ₁ ^ D := by
          gcongr
  have hr₁0 : 0 < r₁ := by linarith
  have hgball : ∀ w ∈ closedBall s₁ r₁, ‖g w‖ ≤ Bg := by
    intro w hw
    have hsub : closedBall s₁ r₁ ⊆ ball s₁ (4 * R) := closedBall_subset_ball (by linarith)
    have hdc : DiffContOnCl ℂ g (ball s₁ r₁) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball s₁ hr₁0.ne']
      exact (hg.mono hsub).differentiableOn
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc (fun w' hw' => ?_) ?_
    · rw [frontier_ball s₁ hr₁0.ne'] at hw'; exact hgsph w' hw'
    · rw [closure_ball s₁ hr₁0.ne']; exact hw
  have hharm : InnerProductSpace.HarmonicOnNhd (fun w => Real.log ‖g w‖) (ball s₁ (4 * R)) :=
    fun w hw => (hg w hw).harmonicAt_log_norm (hg0 w hw)
  obtain ⟨F, hF, hFre⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  set Mb := max 1 (Real.log Bg) with hMbd
  have hBg0 : 0 < Bg := by rw [hBg]; positivity
  have hRe : ∀ w ∈ ball s₁ (3 / 2 * R), (F w).re ≤ Mb := by
    intro w hw
    have hw4 : w ∈ ball s₁ (4 * R) := ball_subset_ball (by linarith) hw
    have hwc : w ∈ closedBall s₁ r₁ := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hw
    have e : (F w).re = Real.log ‖g w‖ := hFre hw4
    rw [e]
    refine le_trans ?_ (le_max_right _ _)
    exact Real.log_le_log (norm_pos_iff.2 (hg0 w hw4)) (hgball w hwc)
  have hlow := re_lower F s₁ (3 / 2 * R) Mb (by positivity) (lt_of_lt_of_le one_pos (le_max_left _ _))
    (hF.mono (ball_subset_ball (by linarith))) hRe z (by linarith)
  have ez : (F z).re = Real.log ‖g z‖ := hFre hzb
  have es : (F s₁).re = Real.log ‖g s₁‖ := hFre (mem_ball_self (by linarith))
  rw [ez, es] at hlow
  have hs₁b : s₁ ∈ ball s₁ (4 * R) := mem_ball_self (by linarith)
  have hPs₁lo : η ^ D ≤ ‖∏ a ∈ S, (s₁ - a) ^ d a‖ := by
    refine prod_norm_ge hη fun a ha => ?_
    by_contra hlt
    push Not at hlt
    exact hηz a (by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt) (hzero a ha)
  have hPs₁hi : ‖∏ a ∈ S, (s₁ - a) ^ d a‖ ≤ (4 * R) ^ D := by
    refine prod_norm_le fun a ha => ?_
    have := hSb a ha
    rw [mem_ball, dist_eq_norm] at this
    rw [norm_sub_rev]; exact this.le
  have hPs₁pos : 0 < ‖∏ a ∈ S, (s₁ - a) ^ d a‖ := lt_of_lt_of_le (by positivity) hPs₁lo
  have hgs₁ : Real.log ‖g s₁‖ = Real.log ‖M s₁‖ - Real.log ‖∏ a ∈ S, (s₁ - a) ^ d a‖ := by
    rw [hfac s₁ hs₁b, norm_mul, Real.log_mul hPs₁pos.ne' (norm_pos_iff.2 (hg0 s₁ hs₁b)).ne']; ring
  have hlogP1 : (D : ℝ) * Real.log η ≤ Real.log ‖∏ a ∈ S, (s₁ - a) ^ d a‖ := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hPs₁lo
  have hlogP2 : Real.log ‖∏ a ∈ S, (s₁ - a) ^ d a‖ ≤ (D : ℝ) * Real.log (4 * R) := by
    rw [← Real.log_pow]; exact Real.log_le_log hPs₁pos hPs₁hi
  have habsg : |Real.log ‖g s₁‖| ≤ L₁ + N * (|Real.log η| + Real.log (4 * R)) := by
    have hl4 : 0 ≤ Real.log (4 * R) := Real.log_nonneg (by linarith)
    have hA : |Real.log ‖∏ a ∈ S, (s₁ - a) ^ d a‖| ≤ (D : ℝ) * (|Real.log η| + Real.log (4 * R)) :=
      abs_between _ _ _ _ hD0 hl4 hlogP1 hlogP2
    have hB : (D : ℝ) * (|Real.log η| + Real.log (4 * R)) ≤ N * (|Real.log η| + Real.log (4 * R)) :=
      mul_le_mul_of_nonneg_right hDN (by positivity)
    rw [hgs₁]
    calc |Real.log ‖M s₁‖ - Real.log ‖∏ a ∈ S, (s₁ - a) ^ d a‖| ≤ |Real.log ‖M s₁‖| + |Real.log ‖∏ a ∈ S, (s₁ - a) ^ d a‖| :=
          abs_sub _ _
      _ ≤ _ := by rw [← hL₁]; linarith
  have hgz : 0 < ‖g z‖ := norm_pos_iff.2 (hg0 z hzb)
  have hPzpos : 0 < ‖∏ a ∈ S, (z - a) ^ d a‖ := lt_of_lt_of_le (by positivity) hPz
  have hMz : Real.log ‖M z‖ = Real.log ‖∏ a ∈ S, (z - a) ^ d a‖ + Real.log ‖g z‖ := by
    rw [hfac z hzb, norm_mul, Real.log_mul hPzpos.ne' hgz.ne']
  have hlogPz : (D : ℝ) * Real.log δ ≤ Real.log ‖∏ a ∈ S, (z - a) ^ d a‖ := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hPz
  have hx1 : ρ₀ / (8 * ((D : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith only [hρ₀1, hD0]
  have hδeq : δ = ρ₀ / (8 * ((D : ℝ) + 1)) := min_eq_left hx1
  have hlδ : -(N * Real.log (8 * (N + 1) / ρ₀)) ≤ (D : ℝ) * Real.log δ := by
    have e1 : Real.log δ = -Real.log (8 * ((D : ℝ) + 1) / ρ₀) := by
      rw [hδeq, ← Real.log_inv, inv_div]
    have l0 : 0 ≤ Real.log (8 * ((D : ℝ) + 1) / ρ₀) := Real.log_nonneg (by
      rw [le_div_iff₀ hρ₀]; linarith only [hρ₀1, hD0])
    have l1 : Real.log (8 * ((D : ℝ) + 1) / ρ₀) ≤ Real.log (8 * (N + 1) / ρ₀) :=
      Real.log_le_log (by positivity) (by gcongr)
    rw [e1]
    have : (D : ℝ) * Real.log (8 * ((D : ℝ) + 1) / ρ₀) ≤ N * Real.log (8 * (N + 1) / ρ₀) :=
      mul_le_mul hDN l1 l0 hN0
    linarith only [this, e1]
  have hy1 : 3 / (4 * ((D : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith only [hD0]
  have hδ₁eq : δ₁ = 3 / (4 * ((D : ℝ) + 1)) := min_eq_left hy1
  have hMbub : Mb ≤ 1 + Real.log C + C * (‖s₁‖ + 3 * R) + N * Real.log (2 * (N + 1)) := by
    have e1 : -Real.log δ₁ = Real.log (4 * ((D : ℝ) + 1) / 3) := by
      rw [hδ₁eq, ← Real.log_inv, inv_div]
    have l0 : 0 ≤ Real.log (4 * ((D : ℝ) + 1) / 3) := Real.log_nonneg (by
      rw [le_div_iff₀ (by norm_num)]; linarith only [hD0])
    have l1 : Real.log (4 * ((D : ℝ) + 1) / 3) ≤ Real.log (2 * (N + 1)) :=
      Real.log_le_log (by positivity) (by linarith only [hDN, hD0])
    have l2 : 0 ≤ Real.log (2 * (N + 1)) := Real.log_nonneg (by linarith only [hN0])
    have hlogBg : Real.log Bg = Real.log C + C * (‖s₁‖ + 3 * R) - (D : ℝ) * Real.log δ₁ := by
      rw [hBg, Real.log_div (by positivity) (by positivity), Real.log_mul hC0.ne' (Real.exp_pos _).ne',
        Real.log_exp, Real.log_pow]
    have hDl : -((D : ℝ) * Real.log δ₁) ≤ N * Real.log (2 * (N + 1)) := by
      have h' : (D : ℝ) * Real.log (4 * ((D : ℝ) + 1) / 3) ≤ N * Real.log (2 * (N + 1)) := mul_le_mul hDN l1 l0 hN0
      calc -((D : ℝ) * Real.log δ₁) = (D : ℝ) * (-Real.log δ₁) := by ring
        _ = (D : ℝ) * Real.log (4 * ((D : ℝ) + 1) / 3) := by rw [e1]
        _ ≤ _ := h'
    have hC3 : 0 ≤ C * (‖s₁‖ + 3 * R) := by positivity
    have hNl : 0 ≤ N * Real.log (2 * (N + 1)) := mul_nonneg hN0 l2
    rw [hMbd]
    apply max_le
    · linarith only [hlogC, hC3, hNl]
    · rw [hlogBg]; linarith only [hDl, hlogC, hC3, hNl]
  have hfin : -loss C L₁ ‖s₁‖ η ρ₀ R ≤
      -(N * Real.log (8 * (N + 1) / ρ₀)) - (4 * Mb + 5 * |Real.log ‖g s₁‖|) := by
    unfold loss
    rw [← hNd]
    exact fin_aux _ _ _ _ _ hMbub habsg
  refine ⟨by rw [hfac z hzb, norm_mul]; positivity, ?_⟩
  rw [hMz]
  exact le_trans hfin (add_le_add (le_trans hlδ hlogPz) (by linarith only [hlow]))

theorem log_le_quarter (y : ℝ) (hy : 0 ≤ y) : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have := Real.log_le_rpow_div hy (by norm_num : (0 : ℝ) < 1 / 4)
  linarith [show y ^ (1 / 4 : ℝ) / (1 / 4) = 4 * y ^ (1 / 4 : ℝ) by ring]

theorem rpow54 (y : ℝ) (hy : 0 < y) : y ^ (5 / 4 : ℝ) = y * y ^ (1 / 4 : ℝ) := by
  rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hy, Real.rpow_one]

theorem five_quarter (K c : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) :
    ∃ K' : ℝ, ∀ x : ℝ, 0 ≤ x → K * (x + c + 1) ^ (5 / 4 : ℝ) ≤ x ^ (3 / 2 : ℝ) / 128 + K' := by
  set ε : ℝ := 1 / (384 * K + 1) with hε
  have hε0 : 0 < ε := by positivity
  set X₀ : ℝ := max (c + 1) ((1 / ε) ^ (4 : ℝ)) with hX₀
  refine ⟨K * (X₀ + c + 1) ^ (5 / 4 : ℝ), fun x hx => ?_⟩
  have h32 : 0 ≤ x ^ (3 / 2 : ℝ) / 128 := by positivity
  by_cases hxs : x ≤ X₀
  · have : (x + c + 1) ^ (5 / 4 : ℝ) ≤ (X₀ + c + 1) ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this hK]
  · push Not at hxs
    have hx1 : c + 1 ≤ x := le_trans (le_max_left _ _) hxs.le
    have hxe : (1 / ε) ^ (4 : ℝ) ≤ x := le_trans (le_max_right _ _) hxs.le
    have hxpos : 0 < x := by linarith
    have hy : x + c + 1 ≤ 2 * x := by linarith
    have h1 : (x + c + 1) ^ (5 / 4 : ℝ) ≤ (2 * x) ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hy (by norm_num)
    have h2 : (2 * x) ^ (5 / 4 : ℝ) ≤ 3 * x ^ (5 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hxpos.le]
      gcongr
      have : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith [show (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 3 by
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show (5 / 4 : ℝ) ≤ 3 / 2 by norm_num)
        have h5 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
        have h6 : Real.sqrt 2 < 1.5 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith]
    have h3 : x ^ (5 / 4 : ℝ) ≤ ε * x ^ (3 / 2 : ℝ) := by
      have hq : 1 / ε ≤ x ^ (1 / 4 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hxe (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rwa [← Real.rpow_mul (by positivity), show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
      have e : x ^ (3 / 2 : ℝ) = x ^ (5 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      have hp : 0 ≤ x ^ (5 / 4 : ℝ) := by positivity
      calc x ^ (5 / 4 : ℝ) = ε * (x ^ (5 / 4 : ℝ) * (1 / ε)) := by field_simp
        _ ≤ ε * (x ^ (5 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by gcongr
        _ = ε * x ^ (3 / 2 : ℝ) := by rw [e]
    have hKε : 3 * K * ε ≤ 1 / 128 := by
      rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hfin : K * (x + c + 1) ^ (5 / 4 : ℝ) ≤ x ^ (3 / 2 : ℝ) / 128 := by
      calc K * (x + c + 1) ^ (5 / 4 : ℝ) ≤ K * (3 * (ε * x ^ (3 / 2 : ℝ))) := by
            gcongr; exact h1.trans (h2.trans (by gcongr))
        _ = (3 * K * ε) * x ^ (3 / 2 : ℝ) := by ring
        _ ≤ (1 / 128) * x ^ (3 / 2 : ℝ) := by gcongr
        _ = x ^ (3 / 2 : ℝ) / 128 := by ring
    have hK' : 0 ≤ K * (X₀ + c + 1) ^ (5 / 4 : ℝ) := by
      have : 0 ≤ X₀ := le_trans (by linarith) (le_max_left _ _)
      positivity
    linarith

theorem term_bound (N A P u κ : ℝ) (hN : 0 ≤ N) (hNA : N ≤ A * P) (hP : 1 ≤ P) (hA : 0 ≤ A) (hu : 0 < u)
    (hκ : 0 < κ) (hy : κ * (N + 1) / u ≤ κ * ((A + 1) * P) / u) :
    N * Real.log (κ * (N + 1) / u) ≤ 4 * A * (κ * (A + 1) / u) ^ (1 / 4 : ℝ) * (P * P ^ (1 / 4 : ℝ)) := by
  have hP0 : 0 < P := by linarith
  have h1 := log_le_quarter (κ * (N + 1) / u) (by positivity)
  have h2 : (κ * (N + 1) / u) ^ (1 / 4 : ℝ) ≤ (κ * ((A + 1) * P) / u) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hy (by norm_num)
  have h3 : (κ * ((A + 1) * P) / u) ^ (1 / 4 : ℝ) = (κ * (A + 1) / u) ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) := by
    rw [show κ * ((A + 1) * P) / u = (κ * (A + 1) / u) * P by ring, Real.mul_rpow (by positivity) hP0.le]
  calc N * Real.log (κ * (N + 1) / u) ≤ N * (4 * (κ * (N + 1) / u) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 hN
    _ ≤ (A * P) * (4 * ((κ * (A + 1) / u) ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ))) := by
        rw [← h3]; exact mul_le_mul hNA (by linarith) (by positivity) (by positivity)
    _ = 4 * A * (κ * (A + 1) / u) ^ (1 / 4 : ℝ) * (P * P ^ (1 / 4 : ℝ)) := by ring

theorem term_bound2 (N A P R : ℝ) (hN : 0 ≤ N) (hNA : N ≤ A * P) (hA : 0 ≤ A) (hR : 0 < R) (hRP : R ≤ P) :
    N * Real.log (4 * R) ≤ 4 * A * (4 : ℝ) ^ (1 / 4 : ℝ) * (P * P ^ (1 / 4 : ℝ)) := by
  have hP0 : 0 < P := by linarith
  have h1 := log_le_quarter (4 * R) (by positivity)
  have h2 : (4 * R) ^ (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hP0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  calc N * Real.log (4 * R) ≤ N * (4 * (4 * R) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h1 hN
    _ ≤ (A * P) * (4 * ((4 : ℝ) ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ))) :=
        mul_le_mul hNA (by linarith) (by positivity) (by positivity)
    _ = 4 * A * (4 : ℝ) ^ (1 / 4 : ℝ) * (P * P ^ (1 / 4 : ℝ)) := by ring

theorem loss_bound (C L₁ s1n η ρ₀ : ℝ) (hC : 1 ≤ C) (hL : 0 ≤ L₁) (hs : 0 ≤ s1n) (hρ₀ : 0 < ρ₀) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ ∀ R : ℝ, 2 ≤ R → loss C L₁ s1n η ρ₀ R ≤ K₁ * (R + 1) ^ (5 / 4 : ℝ) + K₂ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hC0 : 0 < C := by linarith
  set A := (Real.log C + C * s1n + L₁ + 8 * C) / Real.log 2 with hAd
  have hA : 0 ≤ A := by positivity
  set K₁ := 4 * A * (8 * (A + 1) / ρ₀) ^ (1 / 4 : ℝ) + 4 * (4 * A * (2 * (A + 1) / 1) ^ (1 / 4 : ℝ)) +
    5 * (4 * A * (4 : ℝ) ^ (1 / 4 : ℝ)) + 5 * (A * |Real.log η|) + 12 * C with hK₁
  refine ⟨K₁, 4 * (1 + Real.log C + C * s1n) + 5 * L₁, by positivity, fun R hR => ?_⟩
  set P := R + 1 with hPd
  have hP : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  set N := zeroCountBound C L₁ s1n R with hNd
  have hN0 : 0 ≤ N := by
    rw [hNd, zeroCountBound]
    apply div_nonneg _ hlog2.le
    have : 0 ≤ C * (s1n + 8 * R) := mul_nonneg hC0.le (by linarith)
    linarith
  have hNA : N ≤ A * P := by
    rw [hNd, zeroCountBound, hAd, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hlog2.le
    have hR0 : (0 : ℝ) ≤ R := by linarith
    nlinarith [mul_nonneg hlogC hR0, mul_nonneg (mul_nonneg hC0.le hs) hR0, mul_nonneg hL hR0]
  have hNP : N + 1 ≤ (A + 1) * P := by nlinarith
  set Q := P * P ^ (1 / 4 : ℝ) with hQd
  have hq1 : 1 ≤ P ^ (1 / 4 : ℝ) := Real.one_le_rpow hP (by norm_num)
  have hPQ : P ≤ Q := le_mul_of_one_le_right hP0.le hq1
  have t1 := term_bound N A P ρ₀ 8 hN0 hNA hP hA hρ₀ (by norm_num) (by gcongr)
  have t2 := term_bound N A P 1 2 hN0 hNA hP hA one_pos (by norm_num) (by gcongr)
  rw [div_one] at t2
  have t3 := term_bound2 N A P R hN0 hNA hA (by linarith) (by linarith)
  have t4 : N * |Real.log η| ≤ A * |Real.log η| * Q := by
    calc N * |Real.log η| ≤ (A * P) * |Real.log η| := mul_le_mul_of_nonneg_right hNA (abs_nonneg _)
      _ ≤ (A * Q) * |Real.log η| := by gcongr
      _ = A * |Real.log η| * Q := by ring
  have t5 : C * R ≤ C * Q := by gcongr; linarith
  have hlq : loss C L₁ s1n η ρ₀ R ≤ K₁ * Q + (4 * (1 + Real.log C + C * s1n) + 5 * L₁) := by
    unfold loss
    rw [← hNd, hK₁]
    have e1 : 4 * (1 + Real.log C + C * (s1n + 3 * R) + N * Real.log (2 * (N + 1))) =
        4 * (1 + Real.log C + C * s1n) + 12 * (C * R) + 4 * (N * Real.log (2 * (N + 1))) := by ring
    have e2 : 5 * (L₁ + N * (|Real.log η| + Real.log (4 * R))) =
        5 * L₁ + 5 * (N * |Real.log η|) + 5 * (N * Real.log (4 * R)) := by ring
    rw [e1, e2]
    have : K₁ * Q = 4 * A * (8 * (A + 1) / ρ₀) ^ (1 / 4 : ℝ) * Q + 4 * (4 * A * (2 * (A + 1) / 1) ^ (1 / 4 : ℝ) * Q) +
        5 * (4 * A * (4 : ℝ) ^ (1 / 4 : ℝ) * Q) + 5 * (A * |Real.log η| * Q) + 12 * (C * Q) := by rw [hK₁]; ring
    rw [hK₁] at this
    rw [this]
    rw [div_one] at *
    linarith only [t1, t2, t3, t4, t5]
  rw [hPd] at hQd
  rw [rpow54 (R + 1) (by linarith), ← hPd, ← hQd]
  exact hlq

theorem minMod' (M : ℂ → ℂ) (hM : Differentiable ℂ M) (hs₁ : ∃ s₁, M s₁ ≠ 0)
    (hC : ∃ C : ℝ, ∀ s, ‖M s‖ ≤ C * Real.exp (C * ‖s‖)) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ s : ℂ, ∃ r : ℝ, 0 < r ∧ r ≤ ρ₀ ∧
      ∀ z ∈ Metric.sphere s r, C'⁻¹ * Real.exp (-‖z‖ ^ (3 / 2 : ℝ) / 128) ≤ ‖M z‖ := by
  obtain ⟨s₁, h1⟩ := hs₁
  obtain ⟨C₀, hC₀⟩ := hC
  set C := max C₀ 1 with hCd
  have hC1 : 1 ≤ C := le_max_right _ _
  have hMb : ∀ z, ‖M z‖ ≤ C * Real.exp (C * ‖z‖) := by
    intro z
    by_cases h0 : C₀ ≤ 0
    · have := hC₀ z
      have : C₀ * Real.exp (C₀ * ‖z‖) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (Real.exp_pos _).le
      have : 0 ≤ C * Real.exp (C * ‖z‖) := by positivity
      linarith
    · push Not at h0
      refine (hC₀ z).trans ?_
      have e1 : C₀ ≤ C := le_max_left _ _
      have e2 : Real.exp (C₀ * ‖z‖) ≤ Real.exp (C * ‖z‖) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right e1 (norm_nonneg _))
      exact mul_le_mul e1 e2 (Real.exp_pos _).le (by linarith)
  obtain ⟨ε, hε, hεz⟩ := Metric.eventually_nhds_iff.1 (hM.continuous.continuousAt.eventually_ne h1)
  set η := min ε 1 with hηd
  have hη : 0 < η := lt_min hε one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηz : ∀ w ∈ Metric.ball s₁ η, M w ≠ 0 := fun w hw =>
    hεz (lt_of_lt_of_le (Metric.mem_ball.1 hw) (min_le_left _ _))
  set ρ₁ := min ρ₀ 1 with hρ₁d
  have hρ₁ : 0 < ρ₁ := lt_min hρ₀ one_pos
  have hρ₁1 : ρ₁ ≤ 1 := min_le_right _ _
  set L₁ := |Real.log ‖M s₁‖| with hL₁
  obtain ⟨K₁, K₂, hK₁, hloss⟩ := loss_bound C L₁ ‖s₁‖ η ρ₁ hC1 (abs_nonneg _) (norm_nonneg _) hρ₁
  obtain ⟨K₃, h5⟩ := five_quarter K₁ (‖s₁‖ + 3) hK₁ (by positivity)
  refine ⟨Real.exp (K₂ + K₃), Real.exp_pos _, fun s => ?_⟩
  obtain ⟨r, hr0, hr, hcirc⟩ := core M hM s₁ h1 C hC1 hMb η hη hη1 hηz ρ₁ hρ₁ hρ₁1 s
  refine ⟨r, hr0, hr.trans (min_le_left _ _), fun z hz => ?_⟩
  obtain ⟨hpos, hlog⟩ := hcirc z hz
  have hR2 : 2 ≤ ‖s - s₁‖ + 2 := by linarith [norm_nonneg (s - s₁)]
  have hzs : ‖z - s‖ = r := by rw [Metric.mem_sphere, dist_eq_norm] at hz; exact hz
  have hRz : ‖s - s₁‖ + 2 + 1 ≤ ‖z‖ + (‖s₁‖ + 3) + 1 := by
    have : ‖s - s₁‖ ≤ ‖s - z‖ + ‖z‖ + ‖s₁‖ := by
      calc ‖s - s₁‖ = ‖(s - z) + z - s₁‖ := by ring_nf
        _ ≤ ‖(s - z) + z‖ + ‖s₁‖ := norm_sub_le _ _
        _ ≤ ‖s - z‖ + ‖z‖ + ‖s₁‖ := by linarith [norm_add_le (s - z) z]
    rw [show ‖s - z‖ = r by rw [norm_sub_rev]; exact hzs] at this
    linarith [hr.trans hρ₁1]
  have hL := hloss _ hR2
  have hmono : K₁ * (‖s - s₁‖ + 2 + 1) ^ (5 / 4 : ℝ) ≤ K₁ * (‖z‖ + (‖s₁‖ + 3) + 1) ^ (5 / 4 : ℝ) := by
    gcongr
  have hq := h5 ‖z‖ (norm_nonneg _)
  have hlow : -(‖z‖ ^ (3 / 2 : ℝ) / 128) - (K₂ + K₃) ≤ Real.log ‖M z‖ := by
    linarith
  have := Real.exp_le_exp.2 hlow
  rw [Real.exp_log hpos] at this
  calc (Real.exp (K₂ + K₃))⁻¹ * Real.exp (-‖z‖ ^ (3 / 2 : ℝ) / 128)
      = Real.exp (-(‖z‖ ^ (3 / 2 : ℝ) / 128) - (K₂ + K₃)) := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    _ ≤ ‖M z‖ := this

end ArtinGaloisProofs.a12_as
