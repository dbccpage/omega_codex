import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.Statement
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Complex MeasureTheory Set Filter Topology

structure Strip (G : ℂ → ℂ) (a b K : ℝ) : Prop where
  cont : ContinuousOn G {s | a ≤ s.re ∧ s.re ≤ b}
  diff : DifferentiableOn ℂ G {s | a < s.re ∧ s.re < b}
  bd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖G s‖ * (1 + |s.im|) ^ 2 ≤ K

namespace Strip
variable {G : ℂ → ℂ} {a b K : ℝ}

lemma mono (h : Strip G a b K) {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) : Strip G a' b' K :=
  ⟨h.cont.mono fun _ hs => ⟨ha.trans hs.1, hs.2.trans hb⟩,
   h.diff.mono fun _ hs => ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩,
   fun s h1 h2 => h.bd s (ha.trans h1) (h2.trans hb)⟩

lemma bd' (h : Strip G a b K) (x y : ℝ) (h1 : a ≤ x) (h2 : x ≤ b) :
    ‖G (x + y * I)‖ ≤ K * (1 + y ^ 2)⁻¹ := by
  have h3 := h.bd (x + y * I) (by simpa using h1) (by simpa using h2)
  have h4 : (x + y * I : ℂ).im = y := by simp
  rw [h4] at h3
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h3
  nlinarith [abs_nonneg y, sq_abs y]

lemma line_cont (h : Strip G a b K) {σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) :
    Continuous fun y : ℝ => G (σ + y * I) :=
  h.cont.comp_continuous (by fun_prop) fun y => by simpa using ⟨h1, h2⟩

lemma line_int (h : Strip G a b K) {σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) :
    Integrable fun y : ℝ => G (σ + y * I) :=
  (integrable_inv_one_add_sq.const_mul K).mono' (h.line_cont h1 h2).aestronglyMeasurable
    (Eventually.of_forall fun y => h.bd' σ y h1 h2)

lemma horiz (h : Strip G a b K) (hab : a ≤ b) (ε : ℝ) (hε : ε ^ 2 = 1) :
    Tendsto (fun R : ℝ => ∫ x : ℝ in a..b, G (x + (ε * R : ℝ) * I)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => K * (1 + R ^ 2)⁻¹ * |b - a|) atTop (𝓝 (K * 0 * |b - a|)) := by
    refine Tendsto.mul_const _ (Tendsto.const_mul _ ?_)
    exact (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop
  simp only [mul_zero, zero_mul] at h1
  refine squeeze_zero_norm (fun R => ?_) h1
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le hab] at hx
  have := h.bd' x (ε * R) hx.1.le hx.2
  rwa [mul_pow, hε, one_mul] at this

lemma shift (h : Strip G a b K) (hab : a ≤ b) :
    ∫ y : ℝ, G (a + y * I) = ∫ y : ℝ, G (b + y * I) := by
  have ta := intervalIntegral_tendsto_integral (h.line_int le_rfl hab)
    tendsto_neg_atTop_atBot tendsto_id
  have tb := intervalIntegral_tendsto_integral (h.line_int hab le_rfl)
    tendsto_neg_atTop_atBot tendsto_id
  have t := (((h.horiz hab (-1) (by norm_num)).sub (h.horiz hab 1 (by norm_num))).add
    (tb.const_smul I)).sub (ta.const_smul I)
  have e : ∀ R : ℝ, (∫ x : ℝ in a..b, G (x + (-1 * R : ℝ) * I)) -
      (∫ x : ℝ in a..b, G (x + (1 * R : ℝ) * I)) +
      I • (∫ y : ℝ in (-R)..(id R), G (b + y * I)) -
      I • (∫ y : ℝ in (-R)..(id R), G (a + y * I)) = 0 := by
    intro R
    have := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn G ⟨a, -R⟩ ⟨b, R⟩
      (h.cont.mono fun s hs => by
        have := hs.1; simp only [uIcc_of_le hab] at this; exact this)
      (h.diff.mono fun s hs => by
        have := hs.1; simp only [min_eq_left hab, max_eq_right hab] at this; exact this)
    simpa using this
  simp only [e] at t
  have := tendsto_nhds_unique t tendsto_const_nhds
  simp only [sub_zero, zero_add, smul_eq_mul] at this
  exact (mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp this)).symm

lemma cpow (h : Strip G a b K) {u : ℝ} (hu : 0 < u) :
    Strip (fun s => (u : ℂ) ^ s * G s) a b ((u ^ a + u ^ b) * K) := by
  have hd : Differentiable ℂ fun s : ℂ => (u : ℂ) ^ s :=
    fun s => differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hu.ne'))
  refine ⟨hd.continuous.continuousOn.mul h.cont, hd.differentiableOn.mul h.diff, fun s h1 h2 => ?_⟩
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, mul_assoc]
  refine mul_le_mul ?_ (h.bd s h1 h2) (by positivity) (by positivity)
  rcases le_total 1 u with h3 | h3
  · have := Real.rpow_le_rpow_of_exponent_le h3 h2
    have := Real.rpow_pos_of_pos hu a
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hu h3 h1
    have := Real.rpow_pos_of_pos hu b
    linarith

lemma invM_shift (h : Strip G a b K) {σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) {u : ℝ} (hu : 0 < u) :
    inverseMellinIntegral b G u = inverseMellinIntegral σ G u := by
  unfold inverseMellinIntegral
  rw [((h.mono h1 le_rfl).cpow hu).shift h2]

lemma invM_bd (h : Strip G a b K) {σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) :
    ∃ M : ℝ, ∀ u > 0, ‖inverseMellinIntegral b G u‖ ≤ M * u ^ σ := by
  refine ⟨‖(1 / (2 * Real.pi) : ℂ)‖ * ∫ y : ℝ, ‖G (σ + y * I)‖, fun u hu => ?_⟩
  rw [h.invM_shift h1 h2 hu, inverseMellinIntegral, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← integral_mul_const]
  congr 1; ext y
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp [mul_comm]

end Strip

open scoped FourierTransform

lemma invM_eq (σ : ℝ) (G : ℂ → ℂ) {u : ℝ} (hu : 0 < u) :
    inverseMellinIntegral σ G u = (u : ℂ) ^ (σ : ℂ) *
      𝓕⁻ (fun y : ℝ => G (-(((-σ : ℝ) : ℂ) + 2 * Real.pi * y * I))) (-Real.log u) := by
  have h := mellinInv_eq_fourierInv (-σ) (fun s => G (-s)) hu
  rw [smul_eq_mul] at h
  simp only [ofReal_neg, neg_neg] at h ⊢
  rw [← h, mellinInv, inverseMellinIntegral, ← integral_neg_eq_self]
  simp only [smul_eq_mul, real_smul, ofReal_neg]
  congr 1
  · push_cast; ring
  · congr 1; ext y; congr 2 <;> ring

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Complex MeasureTheory Set Filter Topology Asymptotics
open scoped FourierTransform

lemma mellinIntegrand_eq (c : ℝ → ℂ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    mellinIntegrand c s u = (u : ℂ) ^ (-s - 1) • c u := by
  have h0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [mellinIntegrand, cpow_sub _ _ h0, cpow_one, smul_eq_mul]; ring

lemma mellinTransform_eq (c : ℝ → ℂ) (s : ℂ) : mellinTransform c s = mellin c (-s) :=
  setIntegral_congr_fun measurableSet_Ioi fun _ hu => mellinIntegrand_eq c s hu

lemma mellinIntegrand_int_iff (c : ℝ → ℂ) (s : ℂ) :
    IntegrableOn (mellinIntegrand c s) (Ioi 0) ↔ MellinConvergent c (-s) :=
  integrableOn_congr_fun (fun _ hu => mellinIntegrand_eq c s hu) measurableSet_Ioi

lemma mellinTransform_congr {c c' : ℝ → ℂ} (h : ∀ u > 0, c u = c' u) : mellinTransform c = mellinTransform c' := by
  ext s
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by simp only [mellinIntegrand, h u hu]

lemma mellin_integrableOn_and_differentiableAt {c : ℝ → ℂ} {a b K K' : ℝ} (hc : ContinuousOn c (Ioi 0))
    (h0 : ∀ u > 0, u ≤ 1 → ‖c u‖ ≤ K * u ^ b) (h1 : ∀ u ≥ 1, ‖c u‖ ≤ K' * u ^ a)
    {s : ℂ} (ha : a < s.re) (hb : s.re < b) :
    IntegrableOn (mellinIntegrand c s) (Ioi 0) ∧ DifferentiableAt ℂ (mellinTransform c) s := by
  have hl : LocallyIntegrableOn c (Ioi 0) := hc.locallyIntegrableOn measurableSet_Ioi
  have ht : c =O[atTop] (· ^ (-(-a))) := by
    refine IsBigO.of_bound K' ?_
    filter_upwards [eventually_ge_atTop 1] with u hu
    rw [neg_neg, Real.norm_of_nonneg (by positivity)]
    exact h1 u hu
  have hz : c =O[𝓝[>] 0] (· ^ (-(-b))) := by
    refine IsBigO.of_bound K ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with u hu
    rw [neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
    exact h0 u hu.1 hu.2
  have e1 : (-s).re < -a := by simpa using ha
  have e2 : -b < (-s).re := by simpa using hb
  refine ⟨(mellinIntegrand_int_iff c s).mpr (mellinConvergent_of_isBigO_rpow hl ht e1 hz e2), ?_⟩
  have : mellinTransform c = fun s => mellin c (-s) := funext (mellinTransform_eq c)
  rw [this]
  exact (mellin_differentiableAt_of_isBigO_rpow hl ht e1 hz e2).comp s differentiableAt_id.neg

lemma conv_exp {f : ℝ → ℂ} {σ : ℝ} (hf : MellinConvergent f σ) :
    Integrable fun u : ℝ => Real.exp (-σ * u) • f (Real.exp (-u)) := by
  have d : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x :=
    fun x _ ↦ mul_neg_one (Real.exp (-x)) ▸
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
  have im : (Real.exp ∘ Neg.neg) '' (univ : Set ℝ) = Ioi 0 := by
    rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ,
      Real.range_exp]
  have inj : (univ : Set ℝ).InjOn (Real.exp ∘ Neg.neg) :=
    Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)
  rw [MellinConvergent, ← im, integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ d inj, integrableOn_univ] at hf
  refine hf.congr (Eventually.of_forall fun x => ?_)
  have hp := Real.exp_pos (-x)
  simp only [Function.comp, abs_neg, abs_of_pos hp]
  have : ((Real.exp (-x) : ℝ) : ℂ) ^ ((σ : ℂ) - 1) = ((Real.exp (-x) ^ (σ - 1) : ℝ) : ℂ) := by
    rw [ofReal_cpow hp.le]; push_cast; rfl
  rw [this, ← Real.exp_mul, smul_eq_mul, real_smul, real_smul, ← mul_assoc, ← ofReal_mul,
    ← Real.exp_add]
  congr 3; ring

namespace Strip
variable {G : ℂ → ℂ} {a b K : ℝ}

lemma g_eq (G : ℂ → ℂ) (σ : ℝ) : (fun y : ℝ => G (-(((-σ : ℝ) : ℂ) + 2 * Real.pi * y * I))) =
    fun y : ℝ => G (σ + ((-(2 * Real.pi)) * y : ℝ) * I) := by
  ext y; congr 1; push_cast; ring

lemma g_int (h : Strip G a b K) {σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) :
    Integrable fun y : ℝ => G (-(((-σ : ℝ) : ℂ) + 2 * Real.pi * y * I)) := by
  rw [g_eq]
  exact (h.line_int h1 h2).comp_mul_left' (by simp [Real.pi_ne_zero])

lemma g_cont (h : Strip G a b K) {σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) :
    Continuous fun y : ℝ => G (-(((-σ : ℝ) : ℂ) + 2 * Real.pi * y * I)) := by
  rw [g_eq]
  exact (h.line_cont h1 h2).comp (by fun_prop)

lemma invM_cont (h : Strip G a b K) (hab : a ≤ b) : ContinuousOn (inverseMellinIntegral b G) (Ioi 0) := by
  have hF : Continuous (𝓕 (fun y : ℝ => G (-(((-b : ℝ) : ℂ) + 2 * Real.pi * y * I)))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) (h.g_int hab le_rfl)
  refine ContinuousOn.congr ?_ fun u hu => invM_eq b G hu
  refine ContinuousOn.mul (fun u hu => ?_) ?_
  · exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hu))).continuousWithinAt
  · simp only [Real.fourierInv_eq_fourier_neg]
    refine hF.comp_continuousOn ?_
    exact (Real.continuousOn_log.mono fun u hu => ne_of_gt hu).neg.neg

lemma integrableOn_mellinIntegrand_inverseMellin (h : Strip G a b K) {s : ℂ} (h1 : a < s.re) (h2 : s.re < b) :
    IntegrableOn (mellinIntegrand (inverseMellinIntegral b G) s) (Ioi 0) := by
  have hab := (h1.trans h2).le
  obtain ⟨M, hM⟩ := h.invM_bd le_rfl hab
  obtain ⟨M', hM'⟩ := h.invM_bd hab le_rfl
  exact (mellin_integrableOn_and_differentiableAt (h.invM_cont hab) (fun u hu _ => hM' u hu)
    (fun u hu => hM u (one_pos.trans_le hu)) h1 h2).1

lemma mellinTransform_inverse_of_strip (h : Strip G a b K) {s : ℂ} (h1 : a < s.re) (h2 : s.re < b) :
    mellinTransform (inverseMellinIntegral b G) s = G s := by
  have key : (fun v : ℝ => Real.exp (-(-s.re) * v) • inverseMellinIntegral b G (Real.exp (-v))) =
      𝓕⁻ (fun y : ℝ => G (-(((-s.re : ℝ) : ℂ) + 2 * Real.pi * y * I))) := by
    ext v
    have hp := Real.exp_pos (-v)
    rw [h.invM_shift h1.le h2.le hp, invM_eq _ _ hp, Real.log_exp, neg_neg v,
      ← ofReal_cpow hp.le, ← Real.exp_mul, real_smul, ← mul_assoc, ← ofReal_mul, ← Real.exp_add]
    simp [mul_comm]
  have hc : MellinConvergent (inverseMellinIntegral b G) ((-s.re : ℝ) : ℂ) := by
    have := (mellinIntegrand_int_iff _ _).mp (h.integrableOn_mellinIntegrand_inverseMellin (s := (s.re : ℂ)) (by simpa using h1)
      (by simpa using h2))
    simpa using this
  have hi := conv_exp hc
  rw [key] at hi
  have hi' : Integrable (𝓕 (fun y : ℝ => G (-(((-s.re : ℝ) : ℂ) + 2 * Real.pi * y * I)))) := by
    have := hi.comp_neg
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using this
  rw [mellinTransform_eq, mellin_eq_fourier, neg_re, key,
    (h.g_cont h1.le h2.le).fourier_fourierInv_eq (h.g_int h1.le h2.le) hi']
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  conv_rhs => rw [← re_add_im s]
  push_cast
  simp only [neg_im, ofReal_neg]
  field_simp
  ring

end Strip
end CellEstimates.ExpPolynomialsAndLatticeHeights
end
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Complex MeasureTheory Set Filter Topology

lemma norm_mellinIntegrand_le {f : ℝ → ℂ} {s₀ M e u : ℝ} (hu : 0 < u) (h : ‖f u‖ ≤ M * u ^ e) :
    ‖mellinIntegrand f s₀ u‖ ≤ M * u ^ (e - s₀ - 1) := by
  rw [mellinIntegrand_eq _ _ hu, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu]
  have : u ^ (e - s₀ - 1) = u ^ e * u ^ (-(s₀ : ℂ) - 1).re := by
    rw [← Real.rpow_add hu]; congr 1; simp; ring
  rw [this, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma low_bd {f : ℝ → ℂ} {s₀ M e t : ℝ} (ht : 0 < t) (he : s₀ < e)
    (h : ∀ u > 0, u ≤ t → ‖f u‖ ≤ M * u ^ e) :
    ‖∫ u in Ioc 0 t, mellinIntegrand f s₀ u‖ ≤ M * (t ^ (e - s₀) / (e - s₀)) := by
  have hi : IntegrableOn (fun u : ℝ => M * u ^ (e - s₀ - 1)) (Ioc 0 t) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul M).1
  refine (norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact norm_mellinIntegrand_le hu.1 (h u hu.1 hu.2)
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow (by linarith), sub_zero]

lemma high_bd {f : ℝ → ℂ} {s₀ M e t : ℝ} (ht : 0 < t) (he : e < s₀)
    (h : ∀ u > t, ‖f u‖ ≤ M * u ^ e) :
    ‖∫ u in Ioi t, mellinIntegrand f s₀ u‖ ≤ M * (t ^ (e - s₀) / (s₀ - e)) := by
  have hi : IntegrableOn (fun u : ℝ => M * u ^ (e - s₀ - 1)) (Ioi t) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) ht).const_mul M
  refine (norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact norm_mellinIntegrand_le (ht.trans hu) (h u hu)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht, sub_add_cancel,
      ← neg_sub s₀ e, neg_div_neg_eq]

lemma mellinTransform_split {f : ℝ → ℂ} {s : ℂ} (h : IntegrableOn (mellinIntegrand f s) (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    mellinTransform f s = (∫ u in Ioc 0 t, mellinIntegrand f s u) + ∫ u in Ioi t, mellinIntegrand f s u := by
  rw [mellinTransform, ← Ioc_union_Ioi_eq_Ioi ht.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (h.mono_set Ioc_subset_Ioi_self) (h.mono_set (Ioi_subset_Ioi ht.le))]

theorem lemma58c : MellinHolomorphyFromBounds := by
  intro ι τ A B ϱ c C ς s₀ hC hς hs0 hs1 ⟨⟨Λ, hΛ⟩, hϱ, hAB, K, hK⟩ hc hA hz
  have hcϱ : ∀ T (x : ℂ), ‖x‖ ≤ ‖ϱ T * x‖ := fun T x => by
    rw [norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) (hϱ T)
  obtain ⟨T₁, hT₁, hT₁'⟩ := hΛ 1 le_rfl
  have hΛ1 : 1 ≤ Λ := by linarith
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK T₁ 1 one_pos).2.2
    simpa using this
  have hrat : ∀ u ≥ 1, ∀ t, u ≤ t → t ≤ Λ * u → ∀ e : ℝ, t ^ e ≤ Λ ^ |e| * u ^ e := by
    intro u hu t h1 h2 e
    have hu0 : 0 < u := by linarith
    rcases le_total 0 e with he | he
    · rw [abs_of_nonneg he, ← Real.mul_rpow (by linarith) hu0.le]
      exact Real.rpow_le_rpow (by linarith) h2 he
    · exact (Real.rpow_le_rpow_of_nonpos hu0 h1 he).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hΛ1 (abs_nonneg _)))
  set K' := K * (Λ ^ |C - 2 * ς| + Λ ^ |C|) with hK'
  have big : ∀ u ≥ 1, ‖c u‖ ≤ K' * u ^ (C - ς) := by
    intro u hu
    have hu0 : 0 < u := by linarith
    obtain ⟨T, h1, h2⟩ := hΛ u hu
    obtain ⟨b1, b2, -⟩ := hK T u hu0
    rw [← hAB T u hu0] at b2
    have e1 : u ^ ς * τ T ^ (C - 2 * ς) ≤ Λ ^ |C - 2 * ς| * u ^ (C - ς) := by
      refine (mul_le_mul_of_nonneg_left (hrat u hu _ h1 h2 _) (by positivity)).trans (le_of_eq ?_)
      rw [mul_left_comm, ← Real.rpow_add hu0]; congr 2; ring
    have e2 : u ^ (-ς) * τ T ^ C ≤ Λ ^ |C| * u ^ (C - ς) := by
      refine (mul_le_mul_of_nonneg_left (hrat u hu _ h1 h2 _) (by positivity)).trans (le_of_eq ?_)
      rw [mul_left_comm, ← Real.rpow_add hu0]; congr 2; ring
    have e3 : ‖ϱ T * c u‖ ≤ ‖A T u - ϱ T * c u‖ + ‖A T u‖ := by
      have := norm_sub_le (A T u) (A T u - ϱ T * c u)
      rw [sub_sub_cancel] at this; linarith
    have e4 := mul_le_mul_of_nonneg_left e1 hK0
    have e5 := mul_le_mul_of_nonneg_left e2 hK0
    have := hcϱ T (c u)
    rw [hK']; linarith
  have props := fun (s : ℂ) (h1 : C - ς < s.re) (h2 : s.re < ς) =>
    mellin_integrableOn_and_differentiableAt hc (fun u hu _ => (hK T₁ u hu).2.2) big h1 h2
  refine ⟨⟨K', big⟩, fun s h1 h2 => (props s h1 h2).1,
    fun s hs => (props s hs.1 hs.2).2.differentiableWithinAt, ?_⟩
  have hci := (props s₀ (by simp; linarith) (by simp; linarith)).1
  have main : ∀ T, 1 ≤ τ T → ‖mellinTransform c s₀‖ ≤
      (K / (ς - s₀) + K / (s₀ + ς) + K' / (s₀ - (C - ς))) * τ T ^ (C - ς - s₀) := by
    intro T hT
    have ht : 0 < τ T := by linarith
    have hAi : IntegrableOn (mellinIntegrand (A T) s₀) (Ioi 0) := by
      refine (mellin_integrableOn_and_differentiableAt (K := K * τ T ^ (C - 2 * ς) + ‖ϱ T‖ * K) (K' := K * τ T ^ C)
        (a := -ς) (b := ς) (hA T) (fun u hu _ => ?_) (fun u hu => ?_)
        (by simp; linarith) (by simp; linarith)).1
      · obtain ⟨b1, -, b3⟩ := hK T u hu
        have := norm_add_le (A T u - ϱ T * c u) (ϱ T * c u)
        rw [sub_add_cancel, norm_mul] at this
        have := mul_le_mul_of_nonneg_left b3 (norm_nonneg (ϱ T))
        linarith
      · have hu0 : 0 < u := by linarith
        have := (hK T u hu0).2.1
        rw [hAB T u hu0]; linarith
    have l1 := low_bd (f := fun u => A T u - ϱ T * c u) (s₀ := s₀) (M := K * τ T ^ (C - 2 * ς))
      (e := ς) ht (by linarith) fun u hu _ => by have := (hK T u hu).1; linarith
    have l2 := high_bd (f := A T) (s₀ := s₀) (M := K * τ T ^ C) (e := -ς) ht (by linarith)
      fun u hu => by
        have := (hK T u (ht.trans hu)).2.1
        rw [hAB T u (ht.trans hu)]; linarith
    have l3 := high_bd (f := c) (s₀ := s₀) (M := K') (e := C - ς) ht (by linarith)
      fun u hu => big u (by linarith)
    have sA := mellinTransform_split hAi ht
    rw [hz T] at sA
    have e : ∫ u in Ioc 0 (τ T), mellinIntegrand (fun u => A T u - ϱ T * c u) s₀ u =
        (∫ u in Ioc 0 (τ T), mellinIntegrand (A T) s₀ u) - ϱ T * ∫ u in Ioc 0 (τ T), mellinIntegrand c s₀ u := by
      rw [← integral_const_mul, ← integral_sub (hAi.mono_set Ioc_subset_Ioi_self)
        ((hci.mono_set Ioc_subset_Ioi_self).const_mul _)]
      congr 1; ext u; simp only [mellinIntegrand]; ring
    have e' : ϱ T * ∫ u in Ioc 0 (τ T), mellinIntegrand c s₀ u =
        -((∫ u in Ioc 0 (τ T), mellinIntegrand (fun u => A T u - ϱ T * c u) s₀ u) +
          ∫ u in Ioi (τ T), mellinIntegrand (A T) s₀ u) := by
      rw [e]; linear_combination -sA
    have n1 := hcϱ T (∫ u in Ioc 0 (τ T), mellinIntegrand c s₀ u)
    rw [e', norm_neg] at n1
    have n2 := n1.trans (norm_add_le _ _)
    have r1 : K * τ T ^ (C - 2 * ς) * (τ T ^ (ς - s₀) / (ς - s₀)) =
        K / (ς - s₀) * τ T ^ (C - ς - s₀) := by
      rw [show C - ς - s₀ = (C - 2 * ς) + (ς - s₀) by ring, Real.rpow_add ht]; ring
    have r2 : K * τ T ^ C * (τ T ^ (-ς - s₀) / (s₀ - -ς)) =
        K / (s₀ + ς) * τ T ^ (C - ς - s₀) := by
      rw [show C - ς - s₀ = C + (-ς - s₀) by ring, Real.rpow_add ht, sub_neg_eq_add]; ring
    have r3 : K' * (τ T ^ (C - ς - s₀) / (s₀ - (C - ς))) =
        K' / (s₀ - (C - ς)) * τ T ^ (C - ς - s₀) := by ring
    rw [mellinTransform_split hci ht]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, add_mul]; linarith
  set M := K / (ς - s₀) + K / (s₀ + ς) + K' / (s₀ - (C - ς))
  have lim : Tendsto (fun u : ℝ => |M| * u ^ (-(ς + s₀ - C))) atTop (𝓝 (|M| * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith)).const_mul _
  rw [mul_zero] at lim
  refine norm_le_zero_iff.mp (ge_of_tendsto lim ?_)
  filter_upwards [eventually_ge_atTop 1] with u hu
  obtain ⟨T, h1, -⟩ := hΛ u hu
  refine (main T (hu.trans h1)).trans ?_
  rw [show -(ς + s₀ - C) = C - ς - s₀ by ring]
  exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by linarith))
    (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
section

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Complex MeasureTheory Set Filter Topology

theorem mellinStep : MellinStep := by
  intro V _ _ A Φ ς s₀ h ev hev
  induction hev using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨G, hG, hR, h0, hA⟩ := h φ hφ
    obtain ⟨K, hK⟩ := hR (min ς s₀ - 1) (max ς s₀ + 1) 2
    have S : Strip G (min ς s₀ - 1) (max ς s₀ + 1) K :=
      ⟨hG.continuous.continuousOn, hG.differentiableOn, hK⟩
    have a1 := min_le_left ς s₀
    have a2 := min_le_right ς s₀
    have a3 := le_max_left ς s₀
    have a4 := le_max_right ς s₀
    have e : ∀ u > 0, φ (A u) = inverseMellinIntegral (max ς s₀ + 1) G u := fun u hu => by
      rw [hA u hu, S.invM_shift (σ := ς) (by linarith) (by linarith) hu]
    have b1 : min ς s₀ - 1 < (s₀ : ℂ).re := by rw [ofReal_re]; linarith
    have b2 : (s₀ : ℂ).re < max ς s₀ + 1 := by rw [ofReal_re]; linarith
    refine ⟨(S.invM_cont (by linarith)).congr e, ?_, ?_⟩
    · exact (S.integrableOn_mellinIntegrand_inverseMellin b1 b2).congr_fun (fun u hu => by simp only [mellinIntegrand, e u hu])
        measurableSet_Ioi
    · rw [mellinTransform_congr e, S.mellinTransform_inverse_of_strip b1 b2, h0]
  | zero =>
    have : mellinIntegrand (fun u => (0 : Module.Dual ℂ V) (A u)) s₀ = fun _ => 0 := by
      ext u; simp [mellinIntegrand]
    exact ⟨continuousOn_const, by rw [this]; exact integrableOn_zero, by rw [mellinTransform, this, integral_zero]⟩
  | add x y _ _ hx hy =>
    have : mellinIntegrand (fun u => (x + y) (A u)) s₀ =
        fun u => mellinIntegrand (fun u => x (A u)) s₀ u + mellinIntegrand (fun u => y (A u)) s₀ u := by
      ext u; simp only [mellinIntegrand, LinearMap.add_apply]; ring
    refine ⟨hx.1.add hy.1, by rw [this]; exact hx.2.1.add hy.2.1, ?_⟩
    have h1 := hx.2.2
    have h2 := hy.2.2
    rw [mellinTransform] at h1 h2 ⊢
    rw [this, integral_add hx.2.1 hy.2.1, h1, h2, add_zero]
  | smul a x _ hx =>
    have : mellinIntegrand (fun u => (a • x) (A u)) s₀ = fun u => a * mellinIntegrand (fun u => x (A u)) s₀ u := by
      ext u; simp only [mellinIntegrand, LinearMap.smul_apply, smul_eq_mul]; ring
    refine ⟨continuousOn_const.mul hx.1, by rw [this]; exact hx.2.1.const_mul a, ?_⟩
    have h1 := hx.2.2
    rw [mellinTransform] at h1 ⊢
    rw [this, integral_const_mul, h1, mul_zero]

lemma strip58 {P Lf U : ℂ → ℂ} {c : ℝ → ℂ} {ς s₀ : ℝ} (h : MellinFactorisationData P Lf U c ς s₀) {a : ℝ}
    (ha : 0 < a) : ∃ K, Strip (fun s => P s * Lf s * U s) a ς K := by
  obtain ⟨hP, -, hR, hL, -, hLb, -, hUc, hUd, ⟨K₃, hK₃⟩, -⟩ := h
  obtain ⟨K₁, hK₁⟩ := hR a ha 2
  obtain ⟨K₂, hK₂⟩ := hLb a ha
  refine ⟨K₁ * K₂ * K₃, ?_, ?_, fun s h1 h2 => ?_⟩
  · refine ((hP.continuousOn.mono fun s hs => ?_).mul
      (hL.continuousOn.mono fun s hs => ?_)).mul (hUc.mono fun s hs => ?_)
    · have := hs.1; change -1 / 2 < s.re; linarith
    · exact ha.trans_le hs.1
    · change |s.re| ≤ ς; rw [abs_of_pos (ha.trans_le hs.1)]; exact hs.2
  · refine ((hP.mono fun s hs => ?_).mul (hL.mono fun s hs => ?_)).mul (hUd.mono fun s hs => ?_)
    · have := hs.1; change -1 / 2 < s.re; linarith
    · exact ha.trans hs.1
    · change |s.re| < ς; rw [abs_of_pos (ha.trans hs.1)]; exact hs.2
  · have b1 := hK₁ s h1 h2
    have b2 := hK₂ s h1 h2
    have b3 := hK₃ s (by rw [abs_of_pos (ha.trans_le h1)]; exact h2)
    have k1 : 0 ≤ K₁ := le_trans (by positivity) b1
    have k2 : 0 ≤ K₂ := le_trans (by positivity) b2
    calc ‖P s * Lf s * U s‖ * (1 + |s.im|) ^ 2
        = ‖P s‖ * (1 + |s.im|) ^ 2 * ‖Lf s‖ * ‖U s‖ := by rw [norm_mul, norm_mul]; ring
      _ ≤ K₁ * K₂ * K₃ := by gcongr

theorem lemma58d : MellinFactorVanishing := by
  intro P Lf U c ς s₀ hς hs0 hs1 h hc hz
  have F : ∀ s : ℂ, 0 < s.re → s.re < ς → mellinTransform c s = P s * Lf s * U s := by
    intro s h1 h2
    obtain ⟨K, S⟩ := strip58 h (half_pos h1)
    rw [mellinTransform_congr h.2.2.2.2.2.2.2.2.2.2, S.mellinTransform_inverse_of_strip (half_lt_self h1) h2]
  refine ⟨F, ?_⟩
  obtain ⟨hP, hP0, -, -, hL0, -, hM, -, hUd, -, -⟩ := h
  rcases hs0.lt_or_eq with h0 | h0
  · have := F s₀ (by simpa using h0) (by rw [ofReal_re]; linarith)
    rw [hz] at this
    exact (mul_eq_zero.mp this.symm).resolve_left
      (mul_ne_zero hP0 (hL0 _ (by simpa using h0)))
  · subst h0
    obtain ⟨hm, ho⟩ := hM rfl
    obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun s => (Lf s)⁻¹) (𝓝[≠] 0) (𝓝 l) := by
      rcases ho.lt_or_eq with h1 | h1
      · exact ⟨0, tendsto_inv₀_cobounded.comp (tendsto_cobounded_of_meromorphicOrderAt_neg h1)⟩
      · obtain ⟨x, hx, ht⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hm h1
        exact ⟨x⁻¹, ht.inv₀ hx⟩
    have t0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) : ℂ)) :=
      continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have t1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using t0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using ne_of_gt hx
    have cP : ContinuousAt P ((0 : ℝ) : ℂ) :=
      (hP.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
        (by simp; norm_num))).continuousAt
    have cU : ContinuousAt U ((0 : ℝ) : ℂ) :=
      (hUd.differentiableAt ((isOpen_lt continuous_re.abs continuous_const).mem_nhds
        (by simp; linarith))).continuousAt
    have l1 := (hc.tendsto.comp t0).mul (hl.comp t1)
    have l2 := (cP.tendsto.comp t0).mul (cU.tendsto.comp t0)
    have e := tendsto_nhds_unique_of_eventuallyEq l1 l2 (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ς by linarith)] with x hx
      have h1 : 0 < (x : ℂ).re := hx.1
      simp only [Function.comp]
      rw [F x h1 hx.2]
      have := hL0 x h1
      field_simp)
    rw [hz, zero_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hP0

theorem vanishingAtShiftedPoint_holds₂ : VanishingAtShiftedPoint := by
  intro ι τ A B ϱ c C ς s₀ P Lf U hC hς hs0 hs1 hB hV hD
  have hA : ∀ T, ContinuousOn (A T) (Ioi 0) ∧ mellinTransform (A T) s₀ = 0 := by
    intro T
    obtain ⟨V, _, _, 𝒜, Φ, ev, hev, hAe, hΦ⟩ := hV T
    obtain ⟨h1, -, h3⟩ := mellinStep V 𝒜 Φ ς s₀ hΦ ev hev
    exact ⟨h1.congr hAe, by rw [mellinTransform_congr hAe, h3]⟩
  obtain ⟨K, S⟩ := strip58 hD one_pos
  have hc : ContinuousOn c (Ioi 0) := (S.invM_cont hς.le).congr hD.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, -, hd, hz⟩ := lemma58c ι τ A B ϱ c C ς s₀ hC hς hs0 hs1 hB hc (fun T => (hA T).1)
    (fun T => (hA T).2)
  refine (lemma58d P Lf U c ς s₀ hς hs0 hs1 hD ?_ hz).2
  refine (hd.differentiableAt (IsOpen.mem_nhds ?_ ⟨?_, ?_⟩)).continuousAt
  · exact (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  · rw [ofReal_re]; linarith
  · rw [ofReal_re]; linarith

end CellEstimates.ExpPolynomialsAndLatticeHeights
end
