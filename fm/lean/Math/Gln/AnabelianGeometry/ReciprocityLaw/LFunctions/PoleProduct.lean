import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions.Pole
open Filter Topology Complex

section factor
variable {q : ℕ} {z s : ℂ} {W : Multiset ℂ}

def logFactor (q : ℕ) (W : Multiset ℂ) (s : ℂ) : ℂ :=
  (W.map fun z => -log (1 - z * (q : ℂ) ^ (-s))).sum

@[simp] theorem logFactor_zero : logFactor q 0 = 0 := rfl

theorem logFactor_cons :
    logFactor q (z ::ₘ W) = fun s => -log (1 - z * (q : ℂ) ^ (-s)) + logFactor q W s := by
  ext s
  simp only [logFactor, Multiset.map_cons, Multiset.sum_cons]

variable (hq : 2 ≤ q)
include hq

theorem rpow_le_half {t : ℝ} (ht : 1 ≤ t) : (q : ℝ) ^ (-t) ≤ 1 / 2 :=
  calc (q : ℝ) ^ (-t) ≤ (q : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (neg_le_neg ht)
    _ ≤ 1 / 2 := by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ two_pos (mod_cast hq)

theorem norm_mul_cpow_le {a t : ℝ} (hz : ‖z‖ ≤ (q : ℝ) ^ a) (hs : a + t ≤ s.re) :
    ‖z * (q : ℂ) ^ (-s)‖ ≤ (q : ℝ) ^ (-t) := by
  refine (norm_mul_le_of_le hz (norm_natCast_cpow_of_pos (by omega) _).le).trans ?_
  rw [← Real.rpow_add (by positivity), neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith)

theorem mem_slitPlane (hz : ‖z‖ ≤ (q : ℝ) ^ (1 : ℝ)) (hs : 2 < s.re) :
    1 - z * (q : ℂ) ^ (-s) ∈ slitPlane := by
  refine mem_slitPlane_of_norm_lt_one (z := -_) ?_
  rw [norm_neg]
  linarith [norm_mul_cpow_le hq hz (t := 1) (s := s) (by linarith), rpow_le_half hq le_rfl]

theorem norm_logFactor_le {a t : ℝ} (hW : ∀ z ∈ W, ‖z‖ ≤ (q : ℝ) ^ a) (ht : 1 ≤ t)
    (hs : a + t ≤ s.re) : ‖logFactor q W s‖ ≤ W.card * (3 / 2 * (q : ℝ) ^ (-t)) := by
  induction W using Multiset.induction with
  | empty => simp
  | cons z W ih =>
    rw [Multiset.forall_mem_cons] at hW
    have h := norm_mul_cpow_le hq hW.1 hs
    rw [← norm_neg] at h
    have h' := norm_log_one_add_half_le_self (h.trans (rpow_le_half hq ht))
    rw [← sub_eq_add_neg, ← norm_neg] at h'
    rw [logFactor_cons, Multiset.card_cons, Nat.cast_succ]
    exact (norm_add_le_of_le h' (ih hW.2)).trans (by linarith)

theorem differentiableAt_logFactor (hW : ∀ z ∈ W, ‖z‖ ≤ (q : ℝ) ^ (1 : ℝ)) (hs : 2 < s.re) :
    DifferentiableAt ℂ (logFactor q W) s := by
  induction W using Multiset.induction with
  | empty => simp
  | cons z W ih =>
    rw [Multiset.forall_mem_cons] at hW
    have h : DifferentiableAt ℂ (fun s => (q : ℂ) ^ (-s)) s :=
      differentiableAt_id.neg.const_cpow (.inl (by norm_cast; omega))
    rw [logFactor_cons]
    exact (((h.const_mul z).const_sub 1).clog (mem_slitPlane hq hW.1 hs)).neg.add (ih hW.2)

theorem exp_logFactor (hW : ∀ z ∈ W, ‖z‖ ≤ (q : ℝ) ^ (1 : ℝ)) (hs : 2 < s.re) :
    exp (logFactor q W s) = (W.map fun z => 1 - z * (q : ℂ) ^ (-s)).prod⁻¹ := by
  rw [logFactor, exp_multiset_sum, Multiset.map_map, ← Multiset.prod_map_inv]
  refine congrArg _ (Multiset.map_congr rfl fun z hz => ?_)
  rw [Function.comp, exp_neg, exp_log (slitPlane_ne_zero (mem_slitPlane hq (hW z hz) hs))]

theorem le_re_logFactor {b : ℕ} {s : ℝ} (hb : 0 < b) (hW : ∀ z ∈ W, ‖z‖ ≤ √(q : ℝ)) (hs : 2 < s) :
    (q : ℝ) ^ (-(s - 1)) ≤ (logFactor q (.replicate b q + W) s).re +
      W.card * (3 / 2 * (q : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hx : (q : ℂ) * (q : ℂ) ^ (-s : ℂ) = ((q : ℝ) ^ (-(s - 1)) : ℝ) := by
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one, ofReal_mul,
      ofReal_cpow q.cast_nonneg, ofReal_natCast, ofReal_neg]
  have h₀ : 0 ≤ (q : ℝ) ^ (-(s - 1)) := by positivity
  have h₁ := rpow_le_half hq (t := s - 1) (by linarith)
  generalize (q : ℝ) ^ (-(s - 1)) = x at hx h₀ h₁
  have hlog := Real.log_le_sub_one_of_pos (x := 1 - x) (by linarith)
  have herror := neg_le_of_abs_le <| (abs_re_le_norm _).trans <|
    norm_logFactor_le hq (s := s) (t := 3 / 2) (Real.sqrt_eq_rpow q ▸ hW) (by norm_num)
      (by rw [ofReal_re]; linarith)
  rw [logFactor, Multiset.map_add, Multiset.sum_add, ← logFactor.eq_1 q W, Multiset.map_replicate,
    Multiset.sum_replicate, hx, add_re, re_nsmul, neg_re, ← ofReal_one, ← ofReal_sub, log_ofReal_re,
    nsmul_eq_mul]
  nlinarith [Nat.one_le_cast (α := ℝ).2 hb]

end factor

variable {I : Type} {q : I → ℕ} {b N : ℕ} (hq : ∀ i, 2 ≤ q i) (hb : 0 < b)
  (converges : ∀ t : ℝ, 1 < t → Summable fun i => (q i : ℝ) ^ (-t))
  (diverges : ¬ Summable fun i => (q i : ℝ) ^ (-1 : ℝ))
include hq hb converges diverges

theorem exists_unbounded {Z : I → Multiset ℂ} (hN : ∀ i, (Z i).card ≤ N)
    (hZ : ∀ i, ∀ z ∈ Z i, ‖z‖ ≤ √(q i : ℝ)) :
    ∃ g : ℂ → ℂ, (∀ s : ℂ, 2 < s.re → AnalyticAt ℂ g s ∧ HasProd (fun i =>
      ((Multiset.replicate b (q i : ℂ) + Z i).map fun z => 1 - z * (q i : ℂ) ^ (-s)).prod⁻¹) (g s)) ∧
      ∀ M, ¬ ∀ᶠ s : ℝ in 𝓝[>] 2, ‖g s‖ ≤ M := by
  let W i := Multiset.replicate b (q i : ℂ) + Z i
  have hW i z (hz : z ∈ W i) : ‖z‖ ≤ (q i : ℝ) ^ (1 : ℝ) := by
    obtain h | h := Multiset.mem_add.1 hz
    · simp [Multiset.eq_of_mem_replicate h]
    refine (hZ i z h).trans ((Real.sqrt_eq_rpow _).trans_le ?_)
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (one_le_two.trans (hq i))) (by norm_num)
  have bound {t : ℝ} (ht : 2 < t) :
      ∃ u, Summable u ∧ ∀ i (s : ℂ), t ≤ s.re → ‖logFactor (q i) (W i) s‖ ≤ u i := by
    refine ⟨_, ((converges (t - 1) (by linarith)).mul_left (3 / 2)).mul_left ((b + N : ℕ) : ℝ),
      fun i s hs => (norm_logFactor_le (hq i) (t := t - 1) (hW i) (by linarith) (by linarith)).trans ?_⟩
    gcongr
    simpa [W] using hN i
  have hsum {s : ℂ} (hs : 2 < s.re) : Summable fun i => logFactor (q i) (W i) s :=
    have ⟨_, hu, h⟩ := bound hs
    hu.of_norm_bounded fun i => h i s le_rfl
  refine ⟨fun s => exp (∑' i, logFactor (q i) (W i) s), fun s hs => ⟨?_, ?_⟩, fun M hM => diverges ?_⟩
  · obtain ⟨t, ht, hts⟩ := exists_between hs
    obtain ⟨u, hu, h⟩ := bound ht
    have hU : IsOpen {s : ℂ | t < s.re} := isOpen_lt continuous_const continuous_re
    exact (differentiableOn_tsum_of_summable_norm hu (U := {s : ℂ | t < s.re})
      (fun i s hs => (differentiableAt_logFactor (hq i) (hW i) (ht.trans hs)).differentiableWithinAt)
      hU fun i s hs => h i s (le_of_lt hs)).cexp.analyticAt (hU.mem_nhds hts)
  · exact (hsum hs).hasSum.cexp.congr_fun fun i => (exp_logFactor (hq i) (hW i) hs).symm
  obtain ⟨C, hC⟩ := ((converges (3 / 2) (by norm_num)).mul_left (3 / 2)).mul_left (N : ℝ)
  refine summable_of_sum_le (c := M + C) (fun i => Real.rpow_nonneg (q i).cast_nonneg _) fun u => ?_
  have hlim i : Tendsto (fun s : ℝ => (q i : ℝ) ^ (-(s - 1))) (𝓝[>] 2) (𝓝 ((q i : ℝ) ^ (-1 : ℝ))) :=
    tendsto_const_nhds.rpow (tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ (by norm_num))) (.inl (by have := hq i; positivity))
  refine le_of_tendsto (tendsto_finsetSum u fun i _ => hlim i) ?_
  filter_upwards [hM, self_mem_nhdsWithin] with s hM (hs : 2 < s)
  have h := (converges (s - 1) (by linarith)).hasSum
  refine (sum_le_hasSum u (fun i _ => by positivity) h).trans
    ((hasSum_le (fun i => ?_) h ((hasSum_re (hsum (s := s) hs).hasSum).add hC)).trans ?_)
  · refine (le_re_logFactor (hq i) hb (hZ i) hs).trans ?_
    gcongr
    exact hN i
  · rw [norm_exp] at hM
    linarith [(Real.add_one_le_exp _).trans hM]

theorem not_analyticOnNhd {P : I → Polynomial ℂ} (h₀ : ∀ i, (P i).eval 0 = 1)
    (hP : ∀ᶠ i in cofinite, ∃ Z : Multiset ℂ, Z.card ≤ N ∧ (∀ z ∈ Z, ‖z‖ ≤ √(q i : ℝ)) ∧
      ∀ x ≠ 0, (P i).eval x = ((Multiset.replicate b (q i : ℂ) + Z).map fun z => 1 - z * x).prod)
    {f : ℂ → ℂ} {c : ℝ}
    (hf : ∀ s : ℂ, c < s.re → HasProd (fun i => ((P i).eval ((q i : ℂ) ^ (-s)))⁻¹) (f s)) :
    ¬ AnalyticOnNhd ℂ f (insert 2 {s | 2 < s.re}) := by
  intro analytic
  have hq₀ i : (q i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (two_pos.trans_le (hq i)).ne'
  obtain ⟨T, hT⟩ := (eventually_cofinite.1 hP).exists_finset
  choose Z hN hZ hprod using fun i : {i // i ∉ T} => not_not.1 (mt (hT i.1).2 i.2)
  obtain ⟨g, hg, unbounded⟩ := exists_unbounded (q := fun i : {i // i ∉ T} => q i) (fun i => hq i) hb
    (fun t ht => (T.summable_compl_iff (f := fun i => (q i : ℝ) ^ (-t))).2 (converges t ht))
    (mt (T.summable_compl_iff (f := fun i => (q i : ℝ) ^ (-1 : ℝ))).1 diverges) hN hZ
  let E (s : ℂ) := ∏ i ∈ T, (P i).eval ((q i : ℂ) ^ (-s))
  have hE : Differentiable ℂ E := .fun_finsetProd fun i _ =>
    (P i).differentiable.comp (differentiable_id.neg.const_cpow (.inl (hq₀ i)))
  have hlim : Tendsto (fun t : ℝ => E t) atTop (𝓝 (∏ i ∈ T, 1)) := by
    refine tendsto_finsetProd T fun i _ => ((P i).continuous.tendsto' 0 1 (h₀ i)).comp ?_
    simp only [tendsto_zero_iff_norm_tendsto_zero (E := ℂ),
      norm_natCast_cpow_of_pos (two_pos.trans_le (hq i)), neg_re, ofReal_re]
    exact (tendsto_rpow_atBot_of_base_gt_one _ (Nat.one_lt_cast.2 (hq i))).comp tendsto_neg_atTop_atBot
  obtain ⟨t, ht, hc, h₂⟩ := ((hlim.eventually_ne (b₂ := 0) (by simp)).and
    ((eventually_gt_atTop c).and (eventually_gt_atTop 2))).exists
  have equal : Set.EqOn (fun s => E s * f s) g {s | 2 < s.re} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := (t : ℂ))
      (fun s hs => (hE.analyticAt s).mul (analytic s (.inr hs))) (fun s hs => (hg s hs).1)
      (convex_halfSpace_re_gt 2).isPreconnected h₂ ?_
    filter_upwards [hE.continuous.continuousAt.eventually_ne ht,
      (continuous_re.tendsto t).eventually_const_lt hc,
      (continuous_re.tendsto t).eventually_const_lt h₂] with s hs hc h₂
    let F i := ((P i).eval ((q i : ℂ) ^ (-s)))⁻¹
    have h : HasProd (fun i : {i // i ∉ T} => F i) (g s) := (hg s h₂).2.congr_fun fun i => by
      rw [← hprod i _ (cpow_ne_zero_iff.2 (.inl (hq₀ i)))]
    rw [(hf s hc).unique (HasProd.mul_compl (f := F) (s := T) (T.hasProd F) h),
      Finset.prod_inv_distrib]
    exact mul_inv_cancel_left₀ hs _
  have bounded : Tendsto (fun s : ℝ => ‖E s * f s‖) (𝓝 2) (𝓝 ‖E 2 * f 2‖) :=
    ((hE.analyticAt 2).mul (analytic 2 (.inl rfl))).continuousAt.norm.tendsto.comp
      (continuous_ofReal.tendsto 2)
  refine unbounded (‖E 2 * f 2‖ + 1) ?_
  filter_upwards [nhdsWithin_le_nhds (bounded.eventually_le_const (lt_add_one _)),
    self_mem_nhdsWithin] with s h hs
  rwa [← equal (x := s) hs]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions.Pole
