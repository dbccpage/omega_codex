import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.PuncturedPlane.TaylorBounds

open Matrix Topology Filter Complex Metric Polynomial
open scoped Kronecker
noncomputable section
namespace MumfordTateTateForms.Q
open MumfordTateTateForms.V (UniversalCover₂)
variable {S : Finset ℂ} {x : Pl S} {K : IntermediateField ℚ ℂ} {n : ℕ} {Δ : Cusped K n} {F : Type} [Fintype F] [DecidableEq F]

theorem le_exp_im_mul_two_add_abs_re {w : ℂ} (hw : 1 ≤ w.im) :
    2 ≤ Real.exp w.im * (2 + |w.re|) ∧ Real.exp w.im ≤ Real.exp w.im * (2 + |w.re|) := by
  have h1 : 1 ≤ Real.exp w.im := Real.one_le_exp (by linarith)
  have h2 : (2:ℝ) ≤ 2 + |w.re| := by have := abs_nonneg w.re; linarith
  constructor <;> nlinarith [Real.exp_pos w.im]

theorem add_le_pow_add_add_one {b u v : ℝ} {C D : ℕ} (hb : 2 ≤ b) (hu : u ≤ b ^ C) (hv : v ≤ b ^ D) :
    u + v ≤ b ^ (C + D + 1) := by
  have b1 : 1 ≤ b := by linarith
  have e1 : b ^ C ≤ b ^ (C + D) := pow_le_pow_right₀ b1 (by omega)
  have e2 : b ^ D ≤ b ^ (C + D) := pow_le_pow_right₀ b1 (by omega)
  have e3 : 0 ≤ b ^ (C + D) := pow_nonneg (by linarith) _
  rw [pow_succ]; nlinarith

theorem le_of_sq_le_of_one_le {t X : ℝ} (h : t ^ 2 ≤ X) (hX : 1 ≤ X) : t ≤ X := by
  rcases le_or_gt t 1 with h1 | h1
  · linarith
  · nlinarith

theorem moderateGrowth_const (c : ℂ) : Mod (fun _ : UniversalCover₂ x => c) := by
  refine ⟨fun y => ⟨fun _ => c, analyticAt_const, Eventually.of_forall fun _ => rfl⟩, ?_⟩
  intro κ r _ _
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt ‖c‖ (one_lt_two : (1:ℝ) < 2)
  exact ⟨C, fun w hw => hC.le.trans (pow_le_pow_left₀ (by norm_num) (le_exp_im_mul_two_add_abs_re hw).1 C)⟩

theorem lifts_smul_fundamentalGroup {κ : ℂ → UniversalCover₂ x} {p : ℂ → ℂ} (h : Lifts κ p) (g : FundamentalGroup (Pl S) x) :
    Lifts (fun w => g • κ w) p := by
  haveI := V.universalCover_continuousConstSMul (Z := Pl S) (x := x)
  exact ⟨(continuous_const_smul g).comp_continuousOn h.1, fun w hw => by show (g • κ w).1.1 = _; rw [V.smul_def]; exact h.2 w hw⟩

theorem moderateGrowth_add₂ {u v : UniversalCover₂ x → ℂ} (hu : Mod u) (hv : Mod v) : Mod fun y => u y + v y := by
  refine ⟨fun y => HolomorphicAtOnCover.add (hu.1 y) (hv.1 y), fun κ r hr hl => ?_⟩
  obtain ⟨C, hC⟩ := hu.2 κ r hr hl
  obtain ⟨D, hD⟩ := hv.2 κ r hr hl
  exact ⟨C + D + 1, fun w hw => (norm_add_le _ _).trans (add_le_pow_add_add_one (le_exp_im_mul_two_add_abs_re hw).1 (hC w hw) (hD w hw))⟩

theorem moderateGrowth_mul {u v : UniversalCover₂ x → ℂ} (hu : Mod u) (hv : Mod v) : Mod fun y => u y * v y := by
  refine ⟨fun y => HolomorphicAtOnCover.mul (hu.1 y) (hv.1 y), fun κ r hr hl => ?_⟩
  obtain ⟨C, hC⟩ := hu.2 κ r hr hl
  obtain ⟨D, hD⟩ := hv.2 κ r hr hl
  refine ⟨C + D, fun w hw => ?_⟩
  rw [norm_mul, pow_add]
  exact mul_le_mul (hC w hw) (hD w hw) (norm_nonneg _) (pow_nonneg (by linarith [(le_exp_im_mul_two_add_abs_re hw).1]) _)

theorem moderateGrowth_comp_smul {u : UniversalCover₂ x → ℂ} (hu : Mod u) (g : FundamentalGroup (Pl S) x) : Mod fun y => u (g • y) :=
  ⟨fun y => HolomorphicAtOnCover.tr g (hu.1 (g • y)), fun κ r hr hl =>
    hu.2 (fun w => g • κ w) r hr (hl.imp (fun ⟨s, hs, h⟩ => ⟨s, hs, lifts_smul_fundamentalGroup h g⟩) fun h => lifts_smul_fundamentalGroup h g)⟩

theorem moderateGrowth_sum {ι : Type} (J : Finset ι) {f : ι → UniversalCover₂ x → ℂ} (h : ∀ i ∈ J, Mod (f i)) :
    Mod fun y => ∑ i ∈ J, f i y := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using moderateGrowth_const (x := x) 0
  | insert a J ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact moderateGrowth_add₂ (h a (Finset.mem_insert_self a J)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem moderateGrowth_prod {ι : Type} (J : Finset ι) {f : ι → UniversalCover₂ x → ℂ} (h : ∀ i ∈ J, Mod (f i)) :
    Mod fun y => ∏ i ∈ J, f i y := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using moderateGrowth_const (x := x) 1
  | insert a J ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact moderateGrowth_mul (h a (Finset.mem_insert_self a J)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem moderateGrowth_det {G : Type} [Fintype G] [DecidableEq G] {M : UniversalCover₂ x → Matrix G G ℂ}
    (h : ∀ a b, Mod fun y => M y a b) : Mod fun y => (M y).det := by
  simp_rw [Matrix.det_apply']
  exact moderateGrowth_sum _ fun σ _ => moderateGrowth_mul (moderateGrowth_const _) (moderateGrowth_prod _ fun i _ => h _ _)

theorem moderateGrowth_adjugate {G : Type} [Fintype G] [DecidableEq G] {M : UniversalCover₂ x → Matrix G G ℂ}
    (h : ∀ a b, Mod fun y => M y a b) (a b : G) : Mod fun y => (M y).adjugate a b := by
  simp_rw [Matrix.adjugate_apply]
  refine moderateGrowth_det fun i j => ?_
  by_cases hi : i = b
  · simp only [Matrix.updateRow_apply, hi, if_true]
    exact moderateGrowth_const _
  · simp only [Matrix.updateRow_apply, hi, if_false]
    exact h i j

theorem inv_norm_le_of_finite_order_at_cusp {H : ℂ → ℂ} (hd : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → DifferentiableAt ℂ H q)
    (hn : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → H q ≠ 0) {N : ℕ} {A : ℝ}
    (hb : ∀ q : ℂ, q ≠ 0 → ‖q‖ ≤ Real.exp (-1) → ‖H q‖ ≤ A * ‖q‖⁻¹ ^ N) :
    ∃ (B : ℝ) (k : ℕ), ∀ q : ℂ, q ≠ 0 → ‖q‖ ≤ Real.exp (-1) → ‖H q‖⁻¹ ≤ B * ‖q‖⁻¹ ^ k := by
  have ρ0 : 0 < Real.exp (-1) := Real.exp_pos _
  have ρ1 : Real.exp (-1) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  let f : ℂ → ℂ := fun q => q ^ N * H q
  have fd : DifferentiableOn ℂ f (ball 0 (Real.exp (-1)) \ {0}) := fun q hq =>
    ((differentiableAt_id.pow N).mul (hd q hq.2 (by have := mem_ball_zero_iff.1 hq.1; linarith))).differentiableWithinAt
  have fb : BddAbove (norm ∘ f '' (ball 0 (Real.exp (-1)) \ {0})) := by
    refine ⟨A, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have q0 : q ≠ 0 := hq.2
    have hq1 : ‖q‖ ≤ Real.exp (-1) := (mem_ball_zero_iff.1 hq.1).le
    show ‖q ^ N * H q‖ ≤ A
    have e : ‖q‖ ^ N ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 q0)
    rw [norm_mul, norm_pow]
    calc ‖q‖ ^ N * ‖H q‖ ≤ ‖q‖ ^ N * (A * ‖q‖⁻¹ ^ N) := mul_le_mul_of_nonneg_left (hb q q0 hq1) (by positivity)
      _ = A := by rw [inv_pow, mul_left_comm, mul_inv_cancel₀ e, mul_one]
  have hu := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 ρ0) fd fb
  set u := Function.update f 0 (limUnder (𝓝[≠] 0) f) with hudef
  have ua : AnalyticAt ℂ u 0 := hu.analyticAt (ball_mem_nhds 0 ρ0)
  have uq : ∀ q : ℂ, q ≠ 0 → u q = q ^ N * H q := fun q hq => Function.update_of_ne hq _ _
  have utop : analyticOrderAt u 0 ≠ ⊤ := by
    intro ht
    obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (analyticOrderAt_eq_top.1 ht)
    have zpos : 0 < min ε (Real.exp (-1)) / 2 := half_pos (lt_min ε0 ρ0)
    have zn : ‖((min ε (Real.exp (-1)) / 2 : ℝ) : ℂ)‖ = min ε (Real.exp (-1)) / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg zpos.le]
    have z0 : ((min ε (Real.exp (-1)) / 2 : ℝ) : ℂ) ≠ 0 := by
      intro h; rw [h, norm_zero] at zn; linarith
    have hz := hε (y := ((min ε (Real.exp (-1)) / 2 : ℝ) : ℂ))
      (by rw [dist_zero_right, zn]; linarith [min_le_left ε (Real.exp (-1))])
    rw [uq _ z0] at hz
    exact mul_ne_zero (pow_ne_zero _ z0) (hn _ z0 (by rw [zn]; linarith [min_le_right ε (Real.exp (-1))])) hz
  obtain ⟨v, va, v0, hv⟩ := ua.analyticOrderAt_ne_top.1 utop
  have v0p : 0 < ‖v 0‖ := norm_pos_iff.2 v0
  have pow_T_le_of_pow_T_one_le : ∀ᶠ z in 𝓝 (0:ℂ), ‖v 0‖ / 2 ≤ ‖v z‖ :=
    (va.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self v0p))).mono fun z h => h.le
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 (hv.and pow_T_le_of_pow_T_one_le)
  have Kc : IsCompact (closedBall (0:ℂ) (Real.exp (-1)) \ ball 0 (min δ (Real.exp (-1)))) :=
    (isCompact_closedBall 0 _).diff isOpen_ball
  have Kcont : ContinuousOn (fun q => (H q)⁻¹) (closedBall (0:ℂ) (Real.exp (-1)) \ ball 0 (min δ (Real.exp (-1)))) := by
    intro q hq
    have hq1 : ‖q‖ ≤ Real.exp (-1) := mem_closedBall_zero_iff.1 hq.1
    have hq2 : min δ (Real.exp (-1)) ≤ ‖q‖ := by
      have := hq.2; rw [mem_ball_zero_iff, not_lt] at this; exact this
    have q0 : q ≠ 0 := by
      intro h; rw [h, norm_zero] at hq2; exact absurd hq2 (not_le.2 (lt_min δ0 ρ0))
    exact ((hd q q0 (by linarith)).continuousAt.inv₀ (hn q q0 (by linarith))).continuousWithinAt
  obtain ⟨M, hM⟩ := Kc.exists_bound_of_continuousOn Kcont
  refine ⟨2 / ‖v 0‖ + |M|, analyticOrderNatAt u 0, fun q q0 hq => ?_⟩
  have qi1 : 1 ≤ ‖q‖⁻¹ ^ analyticOrderNatAt u 0 :=
    one_le_pow₀ ((one_le_inv₀ (norm_pos_iff.2 q0)).2 (hq.trans ρ1.le))
  by_cases hs : ‖q‖ < min δ (Real.exp (-1))
  · obtain ⟨e1, e2⟩ := hδ (y := q) (by rw [dist_zero_right]; exact lt_of_lt_of_le hs (min_le_left _ _))
    rw [uq q q0] at e1
    simp only [sub_zero, smul_eq_mul] at e1
    have Hq : ‖H q‖ * ‖q‖ ^ N = ‖q‖ ^ analyticOrderNatAt u 0 * ‖v q‖ := by
      have := congrArg norm e1
      rw [norm_mul, norm_mul, norm_pow, norm_pow] at this
      rw [mul_comm]; exact this
    have qN : ‖q‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
    have Hpos : 0 < ‖H q‖ := norm_pos_iff.2 (hn q q0 (by linarith))
    have qk : 0 < ‖q‖ ^ analyticOrderNatAt u 0 := pow_pos (norm_pos_iff.2 q0) _
    have low : ‖q‖ ^ analyticOrderNatAt u 0 * (‖v 0‖ / 2) ≤ ‖H q‖ :=
      calc ‖q‖ ^ analyticOrderNatAt u 0 * (‖v 0‖ / 2) ≤ ‖q‖ ^ analyticOrderNatAt u 0 * ‖v q‖ :=
            mul_le_mul_of_nonneg_left e2 qk.le
        _ = ‖H q‖ * ‖q‖ ^ N := Hq.symm
        _ ≤ ‖H q‖ := mul_le_of_le_one_right Hpos.le qN
    calc ‖H q‖⁻¹ ≤ (‖q‖ ^ analyticOrderNatAt u 0 * (‖v 0‖ / 2))⁻¹ := inv_anti₀ (by positivity) low
      _ = 2 / ‖v 0‖ * ‖q‖⁻¹ ^ analyticOrderNatAt u 0 := by rw [inv_pow, mul_inv, inv_div]; ring
      _ ≤ (2 / ‖v 0‖ + |M|) * ‖q‖⁻¹ ^ analyticOrderNatAt u 0 :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M]) (by positivity)
  · have hK : q ∈ closedBall (0:ℂ) (Real.exp (-1)) \ ball 0 (min δ (Real.exp (-1))) :=
      ⟨mem_closedBall_zero_iff.2 hq, by rw [mem_ball_zero_iff]; exact hs⟩
    have hM' := hM q hK
    rw [norm_inv] at hM'
    calc ‖H q‖⁻¹ ≤ |M| := hM'.trans (le_abs_self M)
      _ ≤ |M| * ‖q‖⁻¹ ^ analyticOrderNatAt u 0 := le_mul_of_one_le_right (abs_nonneg _) qi1
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [div_pos two_pos v0p]) (by positivity)

theorem exp_im_re_neg_I_mul_log (q : ℂ) (hq : q ≠ 0) : exp (I * (-I * log q)) = q ∧ (-I * log q).im = -Real.log ‖q‖ ∧
    (-I * log q).re = arg q := by
  refine ⟨?_, by simp [log_re], by simp [log_im]⟩
  rw [← mul_assoc, show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], one_mul, exp_log hq]

theorem moderateGrowth_inv {u : UniversalCover₂ x → ℂ} (hu : Mod u) (h0 : ∀ y, u y ≠ 0)
    (hi : ∀ (g : FundamentalGroup (Pl S) x) y, u (g • y) ^ 2 = u y ^ 2) : Mod fun y => (u y)⁻¹ := by
  refine ⟨fun y => HolomorphicAtOnCover.inv (hu.1 y) (h0 y), fun κ r hr hl => ?_⟩
  have hsq : ∀ y, HolomorphicAtOnCover (fun y => u y ^ 2) y := fun y =>
    (HolomorphicAtOnCover.mul (hu.1 y) (hu.1 y)).congr (Eventually.of_forall fun y' => pow_two (u y'))
  obtain ⟨g, hg, hga⟩ := descend (f := fun y => u y ^ 2) (fun γ y => hi γ y)
  obtain ⟨C, hC⟩ := hu.2 κ r hr hl
  obtain ⟨p, hlp, hpd⟩ : ∃ p : ℂ → ℂ, Lifts κ p ∧ ∀ q : ℂ, q ≠ 0 → DifferentiableAt ℂ p q := by
    rcases hl with ⟨s, -, h⟩ | h
    · exact ⟨_, h, fun q _ => by fun_prop⟩
    · exact ⟨_, h, fun q hq => (differentiableAt_const _).div differentiableAt_id hq⟩
  have Hk : ∀ w : ℂ, 0 < w.im → g (p (exp (I * w))) = u (κ w) ^ 2 := fun w hw => by
    rw [← hlp.2 w hw]; exact (hg (κ w)).symm
  have wim : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → 0 < (-I * log q).im := fun q q0 q1 => by
    rw [(exp_im_re_neg_I_mul_log q q0).2.1]; linarith [Real.log_neg (norm_pos_iff.2 q0) q1]
  have hd : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → DifferentiableAt ℂ (fun q => g (p q)) q := fun q q0 q1 => by
    have := (hga (κ (-I * log q)) (hsq _)).differentiableAt
    rw [hlp.2 _ (wim q q0 q1), (exp_im_re_neg_I_mul_log q q0).1] at this
    exact this.comp q (hpd q q0)
  have hn : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → g (p q) ≠ 0 := fun q q0 q1 => by
    have := Hk _ (wim q q0 q1)
    rw [(exp_im_re_neg_I_mul_log q q0).1] at this
    rw [this]; exact pow_ne_zero _ (h0 _)
  have hb : ∀ q : ℂ, q ≠ 0 → ‖q‖ ≤ Real.exp (-1) → ‖g (p q)‖ ≤ (2 + Real.pi) ^ (2 * C) * ‖q‖⁻¹ ^ (2 * C) := by
    intro q q0 q1
    have ρ1 : Real.exp (-1) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
    obtain ⟨l1, l2, l3⟩ := exp_im_re_neg_I_mul_log q q0
    have qp : 0 < ‖q‖ := norm_pos_iff.2 q0
    have w1 : 1 ≤ (-I * log q).im := by
      rw [l2]; linarith [(Real.log_le_iff_le_exp qp).2 q1]
    have hexp : Real.exp (-I * log q).im = ‖q‖⁻¹ := by rw [l2, Real.exp_neg, Real.exp_log qp]
    have H1 := Hk _ (by linarith)
    rw [l1] at H1
    rw [H1, norm_pow]
    calc ‖u (κ (-I * log q))‖ ^ 2 ≤ ((Real.exp (-I * log q).im * (2 + |(-I * log q).re|)) ^ C) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hC _ w1) 2
      _ = (Real.exp (-I * log q).im * (2 + |(-I * log q).re|)) ^ (2 * C) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (‖q‖⁻¹ * (2 + Real.pi)) ^ (2 * C) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [hexp, l3]
          exact mul_le_mul_of_nonneg_left (by linarith [abs_arg_le_pi q]) (inv_nonneg.2 (norm_nonneg _))
      _ = (2 + Real.pi) ^ (2 * C) * ‖q‖⁻¹ ^ (2 * C) := by rw [mul_pow, mul_comm]
  obtain ⟨B, k, hB⟩ := inv_norm_le_of_finite_order_at_cusp hd hn hb
  obtain ⟨C0, hC0⟩ := pow_unbounded_of_one_lt B (one_lt_two : (1:ℝ) < 2)
  refine ⟨C0 + k, fun w hw => ?_⟩
  have hb2 := le_exp_im_mul_two_add_abs_re hw
  have qn : ‖exp (I * w)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have q0 : exp (I * w) ≠ 0 := Complex.exp_ne_zero _
  have q1 : ‖exp (I * w)‖ ≤ Real.exp (-1) := by rw [qn]; exact Real.exp_le_exp.2 (by linarith)
  have qi : ‖exp (I * w)‖⁻¹ = Real.exp w.im := by rw [qn, ← Real.exp_neg, neg_neg]
  have e := hB _ q0 q1
  rw [Hk w (by linarith), qi, norm_pow] at e
  have X1 : 1 ≤ (Real.exp w.im * (2 + |w.re|)) ^ (C0 + k) := one_le_pow₀ (by linarith [hb2.1])
  refine le_of_sq_le_of_one_le ?_ X1
  rw [norm_inv, inv_pow, pow_add]
  calc (‖u (κ w)‖ ^ 2)⁻¹ ≤ B * Real.exp w.im ^ k := e
    _ ≤ 2 ^ C0 * Real.exp w.im ^ k := mul_le_mul_of_nonneg_right hC0.le (by positivity)
    _ ≤ (Real.exp w.im * (2 + |w.re|)) ^ C0 * (Real.exp w.im * (2 + |w.re|)) ^ k :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) hb2.1 C0) (pow_le_pow_left₀ (Real.exp_pos _).le hb2.2 k)
          (by positivity) (by positivity)

theorem constantCoeff_taylorSeries_on_cover {u : UniversalCover₂ x → ℂ} (hu : Hol u) : PowerSeries.constantCoeff (tay u) = u (o x) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, tay, dif_pos hu, PowerSeries.coeff_mk]
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  exact ((hu (o x)).choose_spec.2.self_of_nhds).symm

theorem exists_uniform_convergence_taylorSeries (x : Pl S) : ∃ C, ∀ u : UniversalCover₂ x → ℂ, Hol u → Cv C (tay u) := by
  obtain ⟨Z, C, hZ, -, hC⟩ := tay_le x
  refine ⟨Real.exp C, fun u hu C' hC' => ?_⟩
  obtain ⟨B, hB⟩ := hZ.exists_bound_of_continuousOn (f := u) fun y _ => (HolomorphicAtOnCover.cont (hu y)).continuousWithinAt
  refine ⟨|B|, fun j => ?_⟩
  calc ‖PowerSeries.coeff j (tay u)‖ ≤ |B| * Real.exp (C * j) :=
        hC u |B| hu (fun y hy => (hB y hy).trans (le_abs_self B)) j
    _ = |B| * Real.exp C ^ j := by rw [mul_comm C, Real.exp_nat_mul]
    _ ≤ |B| * C' ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos C).le hC'.le j) (abs_nonneg B)

theorem det_sq_eq_one_of_int_mul_eq_one {G : Type} [Fintype G] [DecidableEq G] {M N : Matrix G G ℤ} (h : M * N = 1) :
    (M.map fun a => (a : ℂ)).det ^ 2 = 1 := by
  rw [← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnit_det_of_right_inverse h), Int.cast_one]

theorem taylorStatement_holds : JetTaylorProperty := by
  intro S x
  exact ⟨fun c => ⟨moderateGrowth_const c, tay_const c⟩,
    fun u v hu hv => ⟨fun y => HolomorphicAtOnCover.add (hu y) (hv y), fun y => HolomorphicAtOnCover.mul (hu y) (hv y), tay_add hu hv,
      tay_mul hu hv, constantCoeff_taylorSeries_on_cover hu⟩,
    fun u v hu hv => ⟨moderateGrowth_add₂ hu hv, moderateGrowth_mul hu hv, moderateGrowth_comp_smul hu⟩,
    fun u hu h0 hi => moderateGrowth_inv hu h0 hi, exists_uniform_convergence_taylorSeries x⟩
theorem moderateGrowth_matrix_inv {A : UniversalCover₂ x → Matrix F F ℂ} (h : ∀ a b, Mod fun y => A y a b) (u : ∀ y, IsUnit (A y))
    (d : ∀ (g : FundamentalGroup (Pl S) x) y, (A (g • y)).det ^ 2 = (A y).det ^ 2) (a b) : Mod fun y => (A y)⁻¹ a b := by
  have e : (fun y => (A y)⁻¹ a b) = fun y => ((A y).det)⁻¹ * (A y).adjugate a b := by
    funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact moderateGrowth_mul (moderateGrowth_inv (moderateGrowth_det h)
    (fun y => ((Matrix.isUnit_iff_isUnit_det _).1 (u y)).ne_zero) d) (moderateGrowth_adjugate h a b)
theorem Cusped.mod_inv (Δ : Cusped K n) (a b) : Mod fun y => (Δ.Y y)⁻¹ a b := by
  refine moderateGrowth_matrix_inv Δ.Y_mod Δ.Y_unit (fun g y => ?_) a b
  have e := congrArg Matrix.det (Δ.Y_mon g y)
  rw [Matrix.det_mul] at e
  rw [← e, mul_pow, det_sq_eq_one_of_int_mul_eq_one (M := Δ.ρ g) (N := Δ.ρ g⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]), mul_one]
theorem Frame.mod_inv (Fr : Frame Δ F) (a b) : Mod fun y => (Fr.A y)⁻¹ a b := by
  refine moderateGrowth_matrix_inv Fr.A_mod Fr.A_unit (fun g y => ?_) a b
  rw [Fr.mon g y, Matrix.det_mul, mul_pow, cz,
    det_sq_eq_one_of_int_mul_eq_one (M := Fr.W g) (N := Fr.W g⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one]), one_mul]

end MumfordTateTateForms.Q
