import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Statement
section
open Finset Filter Topology NumberField IsDedekindDomain
namespace DirichletSeriesPositivity

theorem placesQ : RationalPlacesAdmissible := by
  intro S hS
  refine ⟨fun p => by beta_reduce; exact_mod_cast p.2.1.two_le, fun s hs => ?_, fun h => ?_⟩
  · exact (Real.summable_nat_rpow.2 (by linarith : -s < -1)).subtype _
  · have h1 : Summable ((fun n : ℕ => (n : ℝ)⁻¹) ∘ (↑) : ↥{p : ℕ | p.Prime ∧ p ∉ S} → ℝ) := h
    have h2 : Summable ((fun n : ℕ => (n : ℝ)⁻¹) ∘ (↑) : ↥S → ℝ) := hS.summable _
    rw [summable_subtype_iff_indicator] at h1 h2
    refine not_summable_one_div_on_primes ((h1.add h2).of_nonneg_of_le
      (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _) fun n => ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, one_div]
    by_cases a : n.Prime <;> by_cases b : n ∈ S <;> simp [a, b]

theorem summable_finsupp_prod {P : Type*} (w : P → ℝ) (h0 : ∀ p, 0 ≤ w p) (h1 : ∀ p, w p ≤ 1 / 2)
    (hs : Summable w) : Summable fun e : P →₀ ℕ => e.prod fun p k => w p ^ k := by
  classical
  refine summable_of_sum_le (c := Real.exp (2 * ∑' p, w p))
    (fun e => prod_nonneg fun p _ => pow_nonneg (h0 p) _) fun T => ?_
  let F : Finset P := T.biUnion Finsupp.support
  have hF : ∀ e ∈ T, e.support ⊆ F := fun e he => subset_biUnion_of_mem _ he
  let n : ℕ := T.sup (fun e => F.sup e) + 1
  let r : (P →₀ ℕ) → F → ℕ := fun e p => e p
  have inj : Set.InjOn r T := by
    intro a ha b hb h
    ext p
    by_cases hp : p ∈ F
    · exact congrFun h ⟨p, hp⟩
    · rw [Finsupp.notMem_support_iff.1 fun x => hp (hF a ha x),
        Finsupp.notMem_support_iff.1 fun x => hp (hF b hb x)]
  calc ∑ e ∈ T, e.prod (fun p k => w p ^ k) = ∑ e ∈ T, ∏ p : F, w p ^ r e p := by
        refine sum_congr rfl fun e he => ?_
        rw [Finsupp.prod_of_support_subset _ (hF e he) _ (by simp),
          prod_coe_sort F fun p => w p ^ e p]
    _ = ∑ x ∈ T.image r, ∏ p : F, w p ^ x p := (sum_image (f := fun x => ∏ p : F, w p ^ x p) inj).symm
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : F => range n), ∏ p : F, w p ^ x p := by
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
          fun _ _ _ => prod_nonneg fun p _ => pow_nonneg (h0 p) _
        obtain ⟨e, he, rfl⟩ := mem_image.1 hx
        refine Fintype.mem_piFinset.2 fun p => mem_range.2 (Nat.lt_succ_of_le ?_)
        exact (le_sup (f := e) p.2).trans (le_sup (f := fun e : P →₀ ℕ => F.sup e) he)
    _ = ∏ p : F, ∑ k ∈ range n, w p ^ k := (prod_univ_sum _ _).symm
    _ ≤ ∏ p : F, Real.exp (2 * w p) := by
        refine prod_le_prod₀ (fun p _ => sum_nonneg fun _ _ => pow_nonneg (h0 p) _) fun p _ => ?_
        have a := h0 p
        have b := h1 p
        have c := (summable_geometric_of_lt_one a (by linarith)).sum_le_tsum (range n)
          fun _ _ => pow_nonneg a _
        rw [tsum_geometric_of_lt_one a (by linarith)] at c
        refine c.trans (le_trans ?_ (Real.add_one_le_exp _))
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
    _ ≤ _ := by
        rw [← Real.exp_sum, ← mul_sum, sum_coe_sort F w]
        gcongr
        exact hs.sum_le_tsum _ fun p _ => h0 p

variable (K : Type) [Field K] [NumberField K]

theorem ideal_summable_iff {s : ℝ} (hs : 0 < s) :
    (Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) ↔
      LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}) s := by
  rw [← (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I).summable_iff,
    summable_sigma_of_nonneg fun _ => by simp only [Function.comp]; positivity,
    LSeriesSummable, ← summable_norm_iff (f := LSeries.term _ _)]
  refine (and_iff_right fun n => ?_).trans (summable_congr fun n => ?_)
  · have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Ideal.finite_setOfPred_absNorm_eq n
    exact Summable.of_finite
  · have : ∀ y : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        ((fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) ∘
          (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I)) ⟨n, y⟩
          = (n : ℝ) ^ (-s) := fun y => by simp [y.2]
    rw [tsum_congr this, tsum_const, LSeries.norm_term_eq]
    split_ifs with h
    · simp [h, hs.ne']
    · simp [Real.rpow_neg, div_eq_mul_inv]

theorem ideal_summable {s : ℝ} (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s) := by
  rw [ideal_summable_iff K (by linarith)]
  have := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (Complex.ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))
  obtain ⟨x, h1, h2⟩ := (this.and (Ioo_mem_nhdsGT hs)).exists
  refine LSeriesSummable.of_re_le_re (s := x) (by simpa using h2.2.le) ?_
  by_contra h
  exact h1 (by rw [dedekindZeta, LSeries.eq_zero_of_not_LSeriesSummable _ _ h, mul_zero])

theorem ideal_not_summable :
    ¬ Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-1 : ℝ) := by
  rw [ideal_summable_iff K one_pos, LSeriesSummable, ← summable_norm_iff]
  intro h
  refine Complex.ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K)
    (tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) ?_)
  refine Filter.Tendsto.zero_mul_isBoundedUnder_le ?_
    ⟨∑' n, ‖LSeries.term (fun n => Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n})
      (1 : ℝ) n‖, ?_⟩
  · have : Continuous fun s : ℝ => (s : ℂ) - 1 := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · rw [eventually_map]
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact tsum_of_norm_bounded h.hasSum fun n =>
      LSeries.norm_term_le_of_re_le_re _ (by simpa using le_of_lt hs) n

theorem two_le_norm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have a : Ideal.absNorm v.asIdeal ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot
  have b : Ideal.absNorm v.asIdeal ≠ 1 := by simpa [Ideal.absNorm_eq_one_iff] using v.isPrime.ne_top
  omega

theorem primes_not_summable :
    ¬ Summable fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
  intro h
  have S := summable_finsupp_prod _ (fun _ => by positivity) (fun v => by
    rw [one_div]; exact inv_anti₀ two_pos (by exact_mod_cast two_le_norm K v)) h
  have ex : ∀ I : Ideal (𝓞 K), I ≠ 0 →
      ∃ e : HeightOneSpectrum (𝓞 K) →₀ ℕ, e.prod (fun v k => v.asIdeal ^ k) = I := by
    intro I
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ x hx => exact fun _ => ⟨0, by simp [Ideal.isUnit_iff.1 hx]⟩
    | h₃ a p ha hp ih =>
      obtain ⟨e, he⟩ := ih ha
      refine fun _ => ⟨Finsupp.single ⟨p, Ideal.isPrime_of_prime hp, hp.ne_zero⟩ 1 + e, ?_⟩
      rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]), he]; simp
  choose! e he using ex
  have S2 := S.comp_injective (i := fun I : ↥({0}ᶜ : Set (Ideal (𝓞 K))) => e I)
    fun a b hab => Subtype.ext (by rw [← he a a.2, ← he b b.2, show e a = e b from hab])
  refine ideal_not_summable K ((Set.finite_singleton 0).summable_compl_iff.1 (S2.congr fun I => ?_))
  simp only [Function.comp, Real.rpow_neg_one]
  conv_rhs => rw [← he I I.2]
  simp [Finsupp.prod]

theorem placesNF : NumberFieldPlacesAdmissible := by
  intro K _ _ S hS
  refine ⟨fun v => by beta_reduce; exact_mod_cast two_le_norm K v.1, fun s hs => ?_, fun h => ?_⟩
  · exact (ideal_summable K hs).comp_injective (i := fun v : ↥Sᶜ => v.1.asIdeal)
      fun a b h => Subtype.ext (HeightOneSpectrum.ext h)
  · exact primes_not_summable K (hS.summable_compl_iff.1 h)

end DirichletSeriesPositivity
end
section
open Finset Filter Topology Complex
open scoped ComplexOrder
namespace DirichletSeriesPositivity

def AbsolutelyMonotoneAt (c : ℂ) (f : ℂ → ℂ) : Prop := AnalyticAt ℂ f c ∧ ∀ n, 0 ≤ iteratedDeriv n f c

theorem AbsolutelyMonotoneAt.deriv {c f} (h : AbsolutelyMonotoneAt c f) : AbsolutelyMonotoneAt c (deriv f) :=
  ⟨h.1.deriv, fun n => by rw [← iteratedDeriv_succ']; exact h.2 _⟩
theorem AbsolutelyMonotoneAt.add {c f g} (hf : AbsolutelyMonotoneAt c f) (hg : AbsolutelyMonotoneAt c g) : AbsolutelyMonotoneAt c (f + g) :=
  ⟨hf.1.add hg.1, fun n => by
    rw [iteratedDeriv_add hf.1.contDiffAt hg.1.contDiffAt]; exact add_nonneg (hf.2 n) (hg.2 n)⟩
theorem AbsolutelyMonotoneAt.mul {c f g} (hf : AbsolutelyMonotoneAt c f) (hg : AbsolutelyMonotoneAt c g) : AbsolutelyMonotoneAt c (f * g) :=
  ⟨hf.1.mul hg.1, fun n => by
    rw [iteratedDeriv_mul hf.1.contDiffAt hg.1.contDiffAt]
    exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf.2 _)) (hg.2 _)⟩

theorem exp_nonneg_of {z : ℂ} (h : 0 ≤ z) : 1 ≤ exp z := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ z = r :=
    ⟨z.re, (Complex.nonneg_iff.1 h).1, eq_re_of_ofReal_le (r := 0) h⟩
  rw [← ofReal_exp]
  exact_mod_cast Real.one_le_exp hr

theorem AbsolutelyMonotoneAt.mul_exp {c g} (hg : AbsolutelyMonotoneAt c g) (n : ℕ) :
    ∀ u, AbsolutelyMonotoneAt c u → 0 ≤ iteratedDeriv n (fun w => u w * exp (g w)) c := by
  induction n with
  | zero => intro u hu; exact mul_nonneg (hu.2 0) (zero_le_one.trans (exp_nonneg_of (hg.2 0)))
  | succ n ih =>
    intro u hu
    rw [iteratedDeriv_succ']
    have : _root_.deriv (fun w => u w * exp (g w))
        =ᶠ[𝓝 c] fun w => (_root_.deriv u + u * _root_.deriv g) w * exp (g w) := by
      filter_upwards [hu.1.eventually_analyticAt, hg.1.eventually_analyticAt] with w a b
      rw [(a.differentiableAt.hasDerivAt.fun_mul b.differentiableAt.hasDerivAt.cexp).deriv]
      simp; ring
    rw [this.iteratedDeriv_eq]
    exact ih _ (hu.deriv.add (hu.mul hg.deriv))

theorem absolutelyMonotoneAt_const (c : ℂ) {a : ℂ} (ha : 0 ≤ a) : AbsolutelyMonotoneAt c (fun _ => a) :=
  ⟨analyticAt_const, fun n => by rw [iteratedDeriv_const]; split_ifs <;> simp [ha]⟩

theorem absolutelyMonotoneAt_mul_exp {c a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) : AbsolutelyMonotoneAt c (fun w => (a : ℂ) * exp (l * w)) := by
  refine (absolutelyMonotoneAt_const c (a := a) (by exact_mod_cast ha)).mul
    (g := fun w => exp (l * w)) ⟨by fun_prop, fun n => ?_⟩
  rw [iteratedDeriv_cexp_const_mul]
  have : 0 ≤ l ^ n * Real.exp (l * c) := by positivity
  beta_reduce
  exact_mod_cast this

variable {I : Type} {a l : I → ℝ}

theorem norm_term_le (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 ≤ l i) {y : ℝ} (i : I) {w : ℂ}
    (hw : w.re ≤ y) : ‖(a i : ℂ) * exp (l i * w)‖ ≤ a i * Real.exp (l i * y) := by
  rw [norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (ha i)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (ha i)
  simpa using mul_le_mul_of_nonneg_left hw (hl i)

theorem diffOn_tsum (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 ≤ l i) {y : ℝ}
    (hs : Summable fun i => a i * Real.exp (l i * y)) :
    DifferentiableOn ℂ (fun w => ∑' i, (a i : ℂ) * exp (l i * w)) {w | w.re < y} :=
  differentiableOn_tsum_of_summable_norm hs (fun i => by fun_prop)
    (isOpen_lt continuous_re continuous_const) fun i _ hw => norm_term_le ha hl i (le_of_lt hw)

theorem absolutelyMonotoneAt_tsum (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 ≤ l i) {y c : ℝ}
    (hs : Summable fun i => a i * Real.exp (l i * y)) (hc : c < y) :
    AbsolutelyMonotoneAt c (fun w => ∑' i, (a i : ℂ) * exp (l i * w)) := by
  have U : IsOpen {w : ℂ | w.re < y} := isOpen_lt continuous_re continuous_const
  have cU : (c : ℂ) ∈ {w : ℂ | w.re < y} := by simpa using hc
  refine ⟨(diffOn_tsum ha hl hs).analyticAt (U.mem_nhds cU), fun n => ?_⟩
  have T : ∀ n, TendstoLocallyUniformlyOn
      (fun F : Finset I => iteratedDeriv n fun w => ∑ i ∈ F, (a i : ℂ) * exp (l i * w))
      (iteratedDeriv n fun w => ∑' i, (a i : ℂ) * exp (l i * w)) atTop {w : ℂ | w.re < y} := by
    intro n
    induction n with
    | zero =>
      have := tendstoUniformlyOn_tsum (s := {w : ℂ | w.re < y}) hs fun i _ hw =>
        norm_term_le ha hl i (le_of_lt hw)
      exact this.tendstoLocallyUniformlyOn
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      refine ih.deriv (Eventually.of_forall fun F => ?_) U
      have : ContDiff ℂ (n + 1 : ℕ) fun w => ∑ i ∈ F, (a i : ℂ) * exp (l i * w) := by fun_prop
      exact (this.differentiable_iteratedDeriv n (by exact_mod_cast n.lt_succ_self)).differentiableOn
  refine ge_of_tendsto' ((T n).tendsto_at cU) fun F => ?_
  have : AbsolutelyMonotoneAt c fun w => ∑ i ∈ F, (a i : ℂ) * exp (l i * w) := by
    classical
    induction F using Finset.induction_on with
    | empty => simpa using absolutelyMonotoneAt_const c le_rfl
    | insert i F hi ih =>
      simp only [sum_insert hi]
      exact (absolutelyMonotoneAt_mul_exp (ha i) (hl i)).add ih
  exact this.2 n

theorem landau_core (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 ≤ l i) {y τ : ℝ} {Z : ℂ → ℂ}
    (hs : Summable fun i => a i * Real.exp (l i * y))
    (hZ : DifferentiableOn ℂ Z {w | w.re < τ})
    (he : ∀ w : ℂ, w.re < y → exp (∑' i, (a i : ℂ) * exp (l i * w)) = Z w) {x : ℝ} (hx : x < τ) :
    Summable fun i => a i * Real.exp (l i * x) := by
  classical
  set c : ℝ := min x y - 1 with hc
  have cy : c < y := by linarith [min_le_right x y]
  have cx : c < x := by linarith [min_le_left x y]
  refine summable_of_sum_le (c := ‖Z x‖) (fun i => mul_nonneg (ha i) (Real.exp_pos _).le) fun F => ?_
  let b : I → ℝ := fun i => if i ∈ F then 0 else a i
  have hb : ∀ i, 0 ≤ b i := fun i => by simp only [b]; split_ifs <;> simp [ha]
  have hba : ∀ i, b i ≤ a i := fun i => by simp only [b]; split_ifs <;> simp [ha]
  have hsb : Summable fun i => b i * Real.exp (l i * y) :=
    hs.of_nonneg_of_le (fun i => mul_nonneg (hb i) (Real.exp_pos _).le)
      fun i => mul_le_mul_of_nonneg_right (hba i) (Real.exp_pos _).le
  have A := absolutelyMonotoneAt_tsum hb hl hsb cy
  let GF : ℂ → ℂ := fun w => ∑ i ∈ F, (a i : ℂ) * exp (l i * w)
  have ev : (fun w => Z w * exp (-GF w) - 1)
      =ᶠ[𝓝 (c : ℂ)] fun w => 1 * exp (∑' i, (b i : ℂ) * exp (l i * w)) - 1 := by
    have U : IsOpen {w : ℂ | w.re < y} := isOpen_lt continuous_re continuous_const
    filter_upwards [U.mem_nhds (show (c : ℂ) ∈ {w : ℂ | w.re < y} by simpa using cy)] with w hw
    rw [← he w hw, ← exp_add, one_mul]
    congr 2
    have sb : Summable fun i => (b i : ℂ) * exp (l i * w) :=
      hsb.of_norm_bounded fun i => norm_term_le hb hl i (le_of_lt hw)
    have h1 : HasSum (fun i => if i ∈ F then (a i : ℂ) * exp (l i * w) else 0) (GF w) := by
      have := hasSum_sum_of_ne_finset_zero (L := .unconditional I) (s := F)
        (f := fun i => if i ∈ F then (a i : ℂ) * exp (l i * w) else 0) (fun i hi => if_neg hi)
      rwa [sum_congr rfl fun i hi => if_pos hi] at this
    have h2 := (h1.add sb.hasSum).tsum_eq
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add', ← h2]
    refine tsum_congr fun i => ?_
    simp only [b]; split_ifs <;> simp
  have D : DifferentiableOn ℂ (fun w => Z w * exp (-GF w) - 1) (Metric.ball (c : ℂ) (τ - c)) := by
    refine ((hZ.mono fun w hw => ?_).mul (by simp only [GF]; fun_prop)).sub_const 1
    have := (abs_re_le_norm (w - c)).trans_lt (by simpa [dist_eq] using hw)
    simp only [sub_re, ofReal_re] at this
    show w.re < τ
    linarith [le_abs_self (w.re - c)]
  have P := D.nonneg_of_iteratedDeriv_nonneg (fun n => by
    rw [ev.iteratedDeriv_eq]
    cases n with
    | zero => simpa using exp_nonneg_of (A.2 0)
    | succ n =>
      have := A.mul_exp (n + 1) _ (absolutelyMonotoneAt_const c zero_le_one)
      rw [iteratedDeriv_succ'] at this ⊢
      convert this using 2
      funext x
      exact deriv_sub_const _)
    (z := x) (by exact_mod_cast cx.le) (by
      rw [Metric.mem_ball, dist_eq, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
      linarith)
  have g : GF x = ((∑ i ∈ F, a i * Real.exp (l i * x) : ℝ) : ℂ) := by simp [GF]
  rw [g, sub_nonneg] at P
  generalize (∑ i ∈ F, a i * Real.exp (l i * x) : ℝ) = S at P
  have h1 : (1 : ℝ) ≤ ‖Z x * exp (-(S : ℂ))‖ :=
    (Complex.le_def.1 P).1.trans (re_le_norm _)
  rw [norm_mul, norm_exp, neg_re, ofReal_re, Real.exp_neg, ← div_eq_mul_inv,
    one_le_div (Real.exp_pos _)] at h1
  linarith [Real.add_one_le_exp S]

end DirichletSeriesPositivity
end
section
open Finset Filter Topology Complex
namespace DirichletSeriesPositivity
variable {P : Type} {q : P → ℝ} {c : P → ℕ → ℝ}

noncomputable def coA (c : P → ℕ → ℝ) (x : P × ℕ) : ℝ := c x.1 (x.2 + 1) / (x.2 + 1)
noncomputable def coL (q : P → ℝ) (x : P × ℕ) : ℝ := (x.2 + 1) * Real.log (q x.1)

theorem logEulerCoefficient_nonneg (hc : ∀ v j, 0 ≤ c v j) (x) : 0 ≤ coA c x := div_nonneg (hc _ _) (by positivity)
theorem logEulerExponent_nonneg (hq : ∀ v, 1 ≤ q v) (x) : 0 ≤ coL q x :=
  mul_nonneg (by positivity) (Real.log_nonneg (hq _))
theorem ser_eq (hq : ∀ v, 1 ≤ q v) (s : ℝ) :
    logEulerSeriesTerm q c s = fun x => coA c x * Real.exp (coL q x * (-s)) := by
  funext x
  rw [logEulerSeriesTerm, Real.rpow_def_of_pos (by linarith [hq x.1]), coA, coL]
  ring_nf
theorem logEulerSeriesTermComplex_eq (hq : ∀ v, 1 ≤ q v) (s : ℂ) :
    logEulerSeriesTermComplex q c s = fun x => (coA c x : ℂ) * exp (coL q x * (-s)) := by
  funext x
  have : 0 < q x.1 := by linarith [hq x.1]
  rw [logEulerSeriesTermComplex, cpow_def_of_ne_zero (by exact_mod_cast this.ne'), ← ofReal_log this.le, coA, coL]
  push_cast
  ring_nf

theorem landauExp : LandauExp := by
  intro P q c Z σ x₀ hq hc hs hZ he s hσ
  rw [ser_eq hq] at hs ⊢
  refine landau_core (logEulerCoefficient_nonneg hc) (logEulerExponent_nonneg hq) (τ := -σ) (Z := fun w => Z (-w)) hs
    (hZ.comp (by fun_prop) fun w hw => ?_) (fun w hw => ?_) (by linarith)
  · have : w.re < -σ := hw
    show σ < (-w).re
    rw [neg_re]; linarith
  · rw [← he (-w) (by rw [neg_re]; linarith), logEulerSeriesTermComplex_eq hq, neg_neg]

theorem ser_mono (hq : ∀ v, 1 ≤ q v) (hc : ∀ v j, 0 ≤ c v j) {s s' : ℝ} (h : s ≤ s')
    (hs : Summable (logEulerSeriesTerm q c s)) : Summable (logEulerSeriesTerm q c s') := by
  rw [ser_eq hq] at hs ⊢
  refine hs.of_nonneg_of_le (fun x => mul_nonneg (logEulerCoefficient_nonneg hc x) (Real.exp_pos _).le) fun x => ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (by linarith) (logEulerExponent_nonneg hq x))) (logEulerCoefficient_nonneg hc x)

theorem abscissa {ι : Type} [Fintype ι] {z : ι → ℂ} {L : ι → ι → ℂ → ℂ} {e x₀ : ℝ}
    (hq : ∀ v, 1 ≤ q v) (hc : ∀ v j, 0 ≤ c v j) (hL : RS L)
    (he : IsGreatest (Set.range fun i => -(z i).re) e) (hs : Summable (logEulerSeriesTerm q c x₀))
    (hid : ∀ s : ℂ, x₀ < s.re → exp (∑' x, logEulerSeriesTermComplex q c s x)
      = ∏ i, ∏ j, L i j (s + z i + starRingEnd ℂ (z j))) (s : ℝ) :
    Summable (logEulerSeriesTerm q c s) ↔ 1 + 2 * e < s := by
  classical
  have hz : ∀ i, -(z i).re ≤ e := fun i => he.2 ⟨i, rfl⟩
  set σ := 1 + 2 * e with hσ
  have D : DifferentiableOn ℂ (fun s => ∏ i, ∏ j, L i j (s + z i + starRingEnd ℂ (z j)))
      {s | σ < s.re} := by
    refine DifferentiableOn.fun_finsetProd fun i _ => DifferentiableOn.fun_finsetProd fun j _ => ?_
    refine (hL.1 i j).comp (by fun_prop) fun w hw => ?_
    have : σ < w.re := hw
    simp only [Set.mem_ofPred_eq, add_re, conj_re]
    linarith [hz i, hz j]
  refine ⟨fun h => ?_, landauExp P q c _ σ x₀ hq hc hs D hid s⟩
  by_contra hle
  have h := ser_mono hq hc (not_lt.1 hle) h
  rw [ser_eq hq] at h
  have U : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const continuous_re
  have DG : DifferentiableOn ℂ (fun s => exp (∑' x, logEulerSeriesTermComplex q c s x)) {s | σ < s.re} := by
    simp only [logEulerSeriesTermComplex_eq hq]
    refine ((diffOn_tsum (logEulerCoefficient_nonneg hc) (logEulerExponent_nonneg hq) h).comp (f := fun s => -s) (by fun_prop)
      fun w hw => ?_).cexp
    have : σ < w.re := hw
    show (-w).re < -σ
    rw [neg_re]; linarith
  have E := (DG.analyticOnNhd U).eqOn_of_preconnected_of_eventuallyEq (D.analyticOnNhd U)
    (convex_halfSpace_re_gt σ).isPreconnected (z₀ := ((max σ x₀ + 1 : ℝ) : ℂ))
    (by show σ < _; rw [ofReal_re]; linarith [le_max_left σ x₀]) (by
      have V : IsOpen {s : ℂ | x₀ < s.re} := isOpen_lt continuous_const continuous_re
      filter_upwards [V.mem_nhds (x := ((max σ x₀ + 1 : ℝ) : ℂ))
        (by show x₀ < _; rw [ofReal_re]; linarith [le_max_right σ x₀])] with w hw using hid w hw)
  have B : ∀ s : ℝ, σ < s → ‖∏ i, ∏ j, L i j (s + z i + starRingEnd ℂ (z j))‖
      ≤ Real.exp (∑' x, coA c x * Real.exp (coL q x * (-σ))) := by
    intro s hs
    have := E (show (s : ℂ) ∈ {s : ℂ | σ < s.re} by simpa using hs)
    simp only at this
    rw [← this, norm_exp, logEulerSeriesTermComplex_eq hq]
    refine Real.exp_le_exp.2 ((re_le_norm _).trans (tsum_of_norm_bounded h.hasSum fun x => ?_))
    exact norm_term_le (logEulerCoefficient_nonneg hc) (logEulerExponent_nonneg hq) x (by simp; linarith)
  have T : ∀ i j, Tendsto (fun s : ℝ => (s : ℂ) + z i + starRingEnd ℂ (z j)) (𝓝[>] σ)
      (𝓝[≠] ((σ : ℂ) + z i + starRingEnd ℂ (z j))) := by
    intro i j
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto (by fun_prop) σ).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : σ < s := hs
    simp [this.ne']
  choose k hk hk' using fun i j => hL.2.1 i j ((σ : ℂ) + z i + starRingEnd ℂ (z j)) (by
    simp only [add_re, conj_re, ofReal_re]; linarith [hz i, hz j])
  obtain ⟨i0, hi0⟩ := he.1
  have one : (σ : ℂ) + z i0 + starRingEnd ℂ (z i0) = 1 := by
    simp only at hi0
    rw [add_assoc, add_conj, hσ, ← hi0]; push_cast; ring
  have T0 := (hL.2.2 i0).comp (one ▸ T i0 i0)
  have K : 0 < ∏ p ∈ (univ : Finset (ι × ι)).erase (i0, i0), k p.1 p.2 :=
    prod_pos fun p _ => hk _ _
  have ev := (T0.atTop_mul_const K).eventually_gt_atTop
    (Real.exp (∑' x, coA c x * Real.exp (coL q x * (-σ))))
  have all : ∀ᶠ s : ℝ in 𝓝[>] σ, ∀ p : ι × ι,
      k p.1 p.2 ≤ ‖L p.1 p.2 (s + z p.1 + starRingEnd ℂ (z p.2))‖ :=
    eventually_all.2 fun p => (T p.1 p.2).eventually (hk' p.1 p.2)
  obtain ⟨s, h1, h2, h3⟩ := (ev.and (all.and self_mem_nhdsWithin)).exists
  have b := B s h3
  rw [← Fintype.prod_prod_type', norm_prod, ← mul_prod_erase _ _ (mem_univ (i0, i0))] at b
  have := mul_le_mul_of_nonneg_left (prod_le_prod₀ (s := (univ : Finset (ι × ι)).erase (i0, i0))
    (fun p _ => (hk p.1 p.2).le) fun p _ => h2 p)
    (norm_nonneg (L i0 i0 (s + z i0 + starRingEnd ℂ (z i0))))
  exact absurd (h1.trans_le (this.trans b)) (lt_irrefl _)

theorem lemma101 : RankinSelbergConvergenceCriterion := by
  intro P q c ι _ z L e x₀ hq hc hL he hs hid
  have A := abscissa hq hc hL he hs hid
  refine ⟨A, fun n hn h0 h1 => ?_⟩
  have e0 : e ≤ 0 := by
    by_contra h
    have := (A (1 + e)).1 (h1 _ (by linarith))
    linarith
  have nn : ∀ i, 0 ≤ (n i : ℝ) * (z i).re := fun i =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith [show -(z i).re ≤ e from he.2 ⟨i, rfl⟩])
  intro i
  have := (sum_eq_zero_iff_of_nonneg fun i _ => nn i).1 h0 i (mem_univ _)
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (hn i).ne')

end DirichletSeriesPositivity
end
section
open Finset Filter Topology
namespace DirichletSeriesPositivity

theorem arith107c : RealPartZeroOfImaginaryTranslate := by
  intro M z hM hs h
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hM
  have h2 : -starRingEnd ℂ p ∈ M := hs ▸ Multiset.mem_map_of_mem _ hp
  have a := h _ hp
  have b := h _ h2
  simp at a b
  linarith

theorem arith107d : ZeroOfMultiplesBounded := by
  intro x h
  by_contra hx
  have hp : 0 < |x| := abs_pos.2 hx
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / |x|)
  have := h (k + 1) (by omega)
  rw [abs_mul, abs_of_nonneg (by positivity)] at this
  rw [div_lt_iff₀ hp] at hk
  push_cast at this
  nlinarith

theorem arith108 : MaximalMultipleBelowHalf := by
  intro ν h0 h1
  refine ⟨?_, fun k hk a b => ?_⟩
  · have ex : ∃ k : ℕ, ¬ (((k : ℝ) + 1) * ν < 1 / 2) := by
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ν)
      rw [div_lt_iff₀ h0] at hk
      exact ⟨k, by nlinarith⟩
    classical
    have hs := Nat.find_spec ex
    have hne : Nat.find ex ≠ 0 := fun h => by rw [h] at hs; apply hs; simpa using h1
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have := Nat.find_min ex (m := k) (by omega)
    refine ⟨Nat.find ex, by omega, ?_, hs⟩
    rw [hk]; push_cast; exact not_not.1 this
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : ν ≤ k * ν := by nlinarith
    refine ⟨by nlinarith, by linarith, fun h => by nlinarith⟩

theorem deltaConst : DeltaConst := by
  intro P e δ h
  have lim : ∀ v, Tendsto (fun k : ℕ => e k / k) atTop (𝓝 (δ v)) := by
    intro v
    have a : Tendsto (fun k : ℕ => δ v - (1 / 2 : ℝ) / k) atTop (𝓝 (δ v - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [sub_zero] at a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hk']
      linarith [(h v k hk).2]
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [div_le_iff₀ hk']
      linarith [(h v k hk).1]
  refine ⟨lim, fun v w => tendsto_nhds_unique (lim v) (lim w), fun h0 v => ?_⟩
  refine tendsto_nhds_unique (lim v) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp [h0 k hk]

theorem Stable.mem {T : Multiset ℂ} (h : Stable T) {α : ℂ} (ha : α ∈ T) :
    (starRingEnd ℂ α)⁻¹ ∈ T := h ▸ Multiset.mem_map_of_mem _ ha

theorem Stable.exists_one_le {T : Multiset ℂ} (h : Stable T) {α : ℂ} (ha : α ∈ T) (h0 : α ≠ 0) :
    ∃ β ∈ T, 1 ≤ ‖β‖ := by
  rcases le_total 1 ‖α‖ with a | a
  · exact ⟨α, ha, a⟩
  · refine ⟨_, h.mem ha, ?_⟩
    rw [norm_inv, Complex.norm_conj]
    exact (one_le_inv₀ (norm_pos_iff.2 h0)).2 a

theorem powerBounds : PowerBounds := by
  intro a k t q δ e ι _ z B hq hm hT hB he
  have q0 : 0 < q := by linarith
  have nrm : ∀ i (β : ℂ), ‖β * (q : ℂ) ^ (-z i)‖ = ‖β‖ * q ^ (-(z i).re) := by
    intro i β
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0]; simp
  have pw : (q ^ δ) ^ k = q ^ (k * δ) := by rw [mul_comm, Real.rpow_mul q0.le, Real.rpow_natCast]
  constructor
  · obtain ⟨i, hi⟩ := he.1
    obtain ⟨α, ha⟩ := Multiset.exists_mem_of_ne_zero (hB i).1
    obtain ⟨β, hb, h1⟩ := (hB i).2.2.1.exists_one_le ha (fun h => (hB i).2.1 (h ▸ ha))
    have : β * (q : ℂ) ^ (-z i) ∈ ∑ i, (B i).map (fun β => β * (q : ℂ) ^ (-z i)) :=
      Multiset.mem_sum.2 ⟨i, mem_univ _, Multiset.mem_map_of_mem _ hb⟩
    rw [← hT] at this
    obtain ⟨f, -, hf⟩ := Multiset.mem_map.1 this
    have b : ‖∏ j, t (f j)‖ ≤ (q ^ δ) ^ k := by
      rw [norm_prod]
      refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j _ => hm.2 (t (f j)) (Multiset.mem_map_of_mem _ (mem_univ_val _)))).trans ?_
      simp
    rw [hf, nrm, pw] at b
    simp only at hi
    rw [hi] at b
    have : q ^ e ≤ q ^ (k * δ) := le_trans (le_mul_of_one_le_left (by positivity) h1) b
    exact (Real.rpow_le_rpow_left_iff hq).1 this
  · obtain ⟨α, ha, hα⟩ := hm.1
    obtain ⟨j0, -, rfl⟩ := Multiset.mem_map.1 ha
    have : (∏ _j : Fin k, t j0) ∈
        (univ : Finset (Fin k → Fin a)).val.map (fun f => ∏ j, t (f j)) :=
      Multiset.mem_map.2 ⟨fun _ => j0, mem_univ_val _, rfl⟩
    rw [hT] at this
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 this
    obtain ⟨β, hb, hβ⟩ := Multiset.mem_map.1 hi
    have c := congrArg norm hβ
    rw [nrm] at c
    simp only [prod_const, card_univ, Fintype.card_fin, norm_pow, hα, pw] at c
    have d : q ^ (-(z i).re) ≤ q ^ e := Real.rpow_le_rpow_of_exponent_le hq.le (he.2 ⟨i, rfl⟩)
    have : q ^ (k * δ) < q ^ (e + 1 / 2) := by
      rw [← c, Real.rpow_add q0, mul_comm]
      exact mul_lt_mul' d ((hB i).2.2.2 β hb) (norm_nonneg _) (by positivity)
    exact (Real.rpow_lt_rpow_left_iff hq).1 this

theorem weights : Weights := by
  intro m w ν i j k hk
  have hi := i.2
  have hw := (w j).2
  unfold wt
  refine ⟨fun hn => ?_, ?_⟩
  · generalize hx : ν j - (if j < i then 1 else 0) - k = x
    have hx0 : (if i < w j then 1 else 0) ≤ x := by omega
    rcases eq_or_ne x 0 with h0 | h0
    · have : ¬ i < w j := fun h => by simp [h, h0] at hx0
      have h2 : i ≠ w j := fun h => hn ⟨h, by rw [← h]; omega⟩
      have : w j < i := lt_of_le_of_ne (not_lt.1 this) h2.symm
      have : ((w j : ℕ) : ℤ) < i := by exact_mod_cast this
      rw [h0]; omega
    · have : 1 ≤ x := by split_ifs at hx0 <;> omega
      have : (m : ℤ) ≤ m * x := by nlinarith
      omega
  · rintro ⟨rfl, rfl⟩
    simp

theorem weightSubst : WeightSubst := by
  intro K _ m w ν i j k r v T c hr
  have e : (r ^ m)⁻¹ * v - T = (r ^ m)⁻¹ * (v - r ^ m * T) := by field_simp
  have p : (r ^ m)⁻¹ = r ^ (-(m : ℤ)) := by simp
  rw [e, mul_zpow, p, ← zpow_natCast r m, ← zpow_mul, ← zpow_mul]
  unfold wt
  split_ifs
  · have : (m : ℤ) * (ν j - 1 - k) + i - w j
        = -((m : ℤ) - 1 - i) + -(m : ℤ) + -(m : ℤ) * k + m * ν j + (m - 1 - w j) := by ring
    rw [this]; simp only [zpow_add₀ hr]; ring
  · have : (m : ℤ) * (ν j - 0 - k) + i - w j
        = -((m : ℤ) - 1 - i) + -(m : ℤ) * k + m * ν j + (m - 1 - w j) := by ring
    rw [this]; simp only [zpow_add₀ hr]; ring

end DirichletSeriesPositivity
end
section
open Finset Filter Topology
namespace DirichletSeriesPositivity

theorem norm_trPow_le (T : Multiset ℂ) (r : ℝ) (j : ℕ) (h : ∀ α ∈ T, ‖α‖ ≤ r) :
    ‖trPow T j‖ ≤ T.card * r ^ j := by
  induction T using Multiset.induction_on with
  | empty => simp [trPow]
  | cons a T ih =>
    have := ih fun α ha => h α (Multiset.mem_cons_of_mem ha)
    have b : ‖a ^ j‖ ≤ r ^ j := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h a (Multiset.mem_cons_self _ _)) _
    simp only [trPow, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at this ⊢
    refine (norm_add_le _ _).trans ?_
    push_cast; linarith

theorem trPow_cons (a : ℂ) (T : Multiset ℂ) (j : ℕ) : trPow (a ::ₘ T) j = a ^ j + trPow T j := by
  simp [trPow]

theorem Stable.two_mul_count {T : Multiset ℂ} (h : Stable T) :
    2 * T.countP (fun α => 1 < ‖α‖) ≤ T.card := by
  have a : T.countP (fun α => 1 < ‖α‖) ≤ T.countP (fun α => ¬ 1 < ‖α‖) := by
    conv_rhs => rw [← h, Multiset.countP_map]
    rw [Multiset.countP_eq_card_filter]
    refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun α ha => ?_)
    rw [norm_inv, Complex.norm_conj, not_lt]
    exact inv_le_one_of_one_le₀ (le_of_lt ha)
  have := Multiset.card_eq_countP_add_countP (fun α : ℂ => 1 < ‖α‖) T
  omega

theorem traceLower3 : TraceLowerBoundRankLeThree := by
  intro T r hc hs hm hr
  obtain ⟨α, ha, rfl⟩ := hm.1
  have h2 := hs.two_mul_count
  have hb := hs.mem ha
  have nb : ‖(starRingEnd ℂ α)⁻¹‖ = ‖α‖⁻¹ := by rw [norm_inv, Complex.norm_conj]
  obtain ⟨T1, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hb' : (starRingEnd ℂ α)⁻¹ ∈ T1 := by
    refine (Multiset.mem_cons.1 hb).resolve_left fun h => ?_
    rw [h] at nb
    have := inv_lt_one_of_one_lt₀ hr
    linarith
  obtain ⟨T2, rfl⟩ := Multiset.exists_cons_of_mem hb'
  rw [Multiset.countP_cons, Multiset.countP_cons, if_pos hr] at h2
  simp only [Multiset.card_cons] at hc h2
  have h0 : T2.countP (fun α => 1 < ‖α‖) = 0 := by omega
  have := norm_trPow_le T2 1 1 fun β hβ => not_lt.1 (Multiset.countP_eq_zero.1 h0 β hβ)
  have hc' : (T2.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : T2.card ≤ 1)
  rw [trPow_cons, trPow_cons, ← add_assoc, pow_one, pow_one]
  have a0 : α ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : α + (starRingEnd ℂ α)⁻¹ = α * ((1 + (‖α‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    have : ((‖α‖ : ℂ)) ^ 2 = α * starRingEnd ℂ α := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    push_cast
    rw [this]
    have : starRingEnd ℂ α ≠ 0 := by simpa using a0
    field_simp
  have n : ‖α + (starRingEnd ℂ α)⁻¹‖ = ‖α‖ + ‖α‖⁻¹ := by
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have := norm_sub_norm_le (α + (starRingEnd ℂ α)⁻¹) (-trPow T2 1)
  rw [norm_neg, sub_neg_eq_add] at this
  linarith

theorem traceLower5 : TraceLowerBoundRankLeFive := by
  intro T r hc hs hm hr
  obtain ⟨α, ha, rfl⟩ := hm.1
  have h2 := hs.two_mul_count
  obtain ⟨T1, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hr1 : 1 < ‖α‖ := by linarith
  rw [Multiset.countP_cons, if_pos hr1] at h2
  simp only [Multiset.card_cons] at hc h2
  have low : ∀ x y : ℂ, ‖x‖ - ‖y‖ ≤ ‖x + y‖ := fun x y => by
    have := norm_sub_norm_le x (-y)
    rwa [norm_neg, sub_neg_eq_add] at this
  by_cases h0 : T1.countP (fun α => 1 < ‖α‖) = 0
  · have := norm_trPow_le T1 1 1 fun β hβ => not_lt.1 (Multiset.countP_eq_zero.1 h0 β hβ)
    have hc' : (T1.card : ℝ) ≤ 4 := by exact_mod_cast (by omega : T1.card ≤ 4)
    refine le_max_of_le_left ?_
    have b := low α (trPow T1 1)
    rw [trPow_cons, pow_one]
    have c : ‖α‖ / 2 ≤ ‖α + trPow T1 1‖ := by linarith
    nlinarith
  · obtain ⟨β, hb, hβ⟩ := Multiset.countP_pos.1 (Nat.pos_of_ne_zero h0)
    obtain ⟨T2, rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.countP_cons, if_pos hβ] at h2
    simp only [Multiset.card_cons] at hc h2
    have h0 : T2.countP (fun α => 1 < ‖α‖) = 0 := by omega
    have t := fun j => norm_trPow_le T2 1 j
      fun β hβ => not_lt.1 (Multiset.countP_eq_zero.1 h0 β hβ)
    have hc' : (T2.card : ℝ) ≤ 3 := by exact_mod_cast (by omega : T2.card ≤ 3)
    simp only [one_pow, mul_one] at t
    rcases le_total ‖α + β‖ (‖α‖ / 2) with h | h
    · refine le_max_of_le_right ?_
      rw [trPow_cons, trPow_cons, ← add_assoc]
      have b := low (α ^ 2 + β ^ 2) (trPow T2 2)
      have c := low (2 * α ^ 2) ((α + β) * ((α + β) + -(2 * α)))
      have e : 2 * α ^ 2 + (α + β) * ((α + β) + -(2 * α)) = α ^ 2 + β ^ 2 := by ring
      have d := norm_add_le (α + β) (-(2 * α))
      rw [e, norm_mul, norm_mul, norm_pow] at c
      rw [norm_neg, norm_mul] at d
      simp only [Complex.norm_ofNat] at c d
      have f : ‖α + β‖ * ‖α + β + -(2 * α)‖ ≤ (‖α‖ / 2) * (‖α‖ / 2 + 2 * ‖α‖) :=
        mul_le_mul h (by linarith) (norm_nonneg _) (by linarith)
      nlinarith [t 2]
    · refine le_max_of_le_left ?_
      rw [trPow_cons, trPow_cons, ← add_assoc, pow_one, pow_one]
      have b := low (α + β) (trPow T2 1)
      have c : ‖α‖ / 2 - 3 ≤ ‖α + β + trPow T2 1‖ := by linarith [t 1]
      have d : (‖α‖ / 2 - 3) ^ 2 ≤ ‖α + β + trPow T2 1‖ ^ 2 := pow_le_pow_left₀ (by linarith) c 2
      nlinarith

end DirichletSeriesPositivity
end
section
open Finset Filter Topology
namespace DirichletSeriesPositivity
variable {P : Type} {q : P → ℝ}

theorem ser_summable (hq : Places q) {c : P → ℕ → ℝ} {C β s : ℝ} (hc : ∀ v j, 0 ≤ c v j)
    (hC : ∀ v j, c v j ≤ C * (q v ^ β) ^ j) (h1 : Summable fun v => c v 1 * q v ^ (-s))
    (hs : β + 1 / 2 < s) : Summable (logEulerSeriesTerm q c s) := by
  set u := s - β with hu
  have q0 : ∀ v, 0 < q v := fun v => by linarith [hq.1 v]
  have ρ1 : (2 : ℝ) ^ (-u) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have ρ0 : 0 < (2 : ℝ) ^ (-u) := by positivity
  have S := (h1.add ((hq.2.1 (2 * u) (by linarith)).mul_left (|C| / 2 ^ (-u)))).mul_of_nonneg
    (summable_geometric_of_lt_one ρ0.le ρ1)
    (fun v => add_nonneg (mul_nonneg (hc _ _) (Real.rpow_pos_of_pos (q0 v) _).le)
      (mul_nonneg (by positivity) (Real.rpow_pos_of_pos (q0 v) _).le)) (fun k => by positivity)
  refine S.of_nonneg_of_le (fun x => ?_) ?_
  · exact div_nonneg (mul_nonneg (hc _ _) (Real.rpow_pos_of_pos (q0 _) _).le) (by positivity)
  · rintro ⟨v, k⟩
    have := q0 v
    have c1 := hc v 1
    rcases k with _ | k
    · simp only [logEulerSeriesTerm, zero_add, Nat.cast_zero, one_mul, div_one, pow_zero, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [logEulerSeriesTerm]
      have a : q v ^ (-u) ≤ 2 ^ (-u) := Real.rpow_le_rpow_of_nonpos two_pos (hq.1 v) (by linarith)
      have b : (q v ^ β) ^ (k + 1 + 1) * q v ^ (-((((k + 1 : ℕ) : ℝ) + 1) * s))
          = q v ^ (-(2 * u)) * (q v ^ (-u)) ^ k := by
        simp only [← Real.rpow_natCast, ← Real.rpow_mul this.le, ← Real.rpow_add this]
        congr 1; push_cast; ring
      calc _ ≤ c v (k + 1 + 1) * q v ^ (-((((k + 1 : ℕ) : ℝ) + 1) * s)) :=
            div_le_self (mul_nonneg (hc _ _) (by positivity)) (by simp; positivity)
        _ ≤ |C| * (q v ^ β) ^ (k + 1 + 1) * q v ^ (-((((k + 1 : ℕ) : ℝ) + 1) * s)) := by
            gcongr
            exact (hC _ _).trans (by gcongr; exact le_abs_self _)
        _ = |C| * (q v ^ (-(2 * u)) * (q v ^ (-u)) ^ k) := by rw [mul_assoc, b]
        _ ≤ |C| * (q v ^ (-(2 * u)) * (2 ^ (-u)) ^ k) := by gcongr
        _ = (|C| / 2 ^ (-u) * q v ^ (-(2 * u))) * (2 ^ (-u)) ^ (k + 1) := by field_simp; ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

theorem ser_first {c : P → ℕ → ℝ} {s : ℝ} (h : Summable (logEulerSeriesTerm q c s)) :
    Summable fun v => c v 1 * q v ^ (-s) := by
  have := h.comp_injective (i := fun v => (v, 0)) (fun _ _ h => (Prod.ext_iff.1 h).1)
  refine this.congr fun v => ?_
  simp [logEulerSeriesTerm]

theorem delta_nonneg (hq : Places q) {t : P → Multiset ℂ} {δ : ℝ}
    (h : ∀ v, Stable (t v) ∧ IsMaxMod (t v) (q v ^ δ)) : 0 ≤ δ := by
  have : Nonempty P := by
    by_contra hP
    rw [not_nonempty_iff] at hP
    exact hq.2.2 Summable.of_finite
  obtain ⟨v⟩ := this
  have q1 : 1 < q v := by linarith [hq.1 v]
  obtain ⟨α, ha, hα⟩ := (h v).2.1
  obtain ⟨β, hb, h1⟩ := (h v).1.exists_one_le ha (norm_pos_iff.1 (by rw [hα]; positivity))
  have := h1.trans ((h v).2.2 β hb)
  rwa [← Real.rpow_zero (q v), Real.rpow_le_rpow_left_iff q1] at this

theorem prop107a3 : ExponentVanishingRankLeThree := by
  intro P q t δ hq ht hRS
  refine ((delta_nonneg hq fun v => (ht v).2).eq_or_lt.resolve_right fun hδ => ?_).symm
  refine hq.2.2 (((hRS (1 + δ) (by linarith)).mul_left 4).of_nonneg_of_le
    (fun v => inv_nonneg.2 (by linarith [hq.1 v])) fun v => ?_)
  have q1 : 1 < q v := by linarith [hq.1 v]
  have q0 : 0 < q v := by linarith
  have r1 : 1 < q v ^ δ := Real.one_lt_rpow q1 hδ
  have a := traceLower3 _ _ (ht v).1 (ht v).2.1 (ht v).2.2 r1
  rw [Real.rpow_neg q0.le, Real.rpow_add q0, Real.rpow_one]
  generalize q v ^ δ = r at *
  have b : r / 2 ≤ r + r⁻¹ - 1 := by
    have : r * r⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
    nlinarith [sq_nonneg (r - 1)]
  have c : (r / 2) ^ 2 ≤ ‖trPow (t v) 1‖ ^ 2 := pow_le_pow_left₀ (by linarith) (b.trans a) 2
  calc (q v)⁻¹ ≤ r * (q v)⁻¹ := le_mul_of_one_le_left (by positivity) r1.le
    _ = 4 * ((r / 2) ^ 2 * (q v * r)⁻¹) := by field_simp; norm_num
    _ ≤ _ := by gcongr

theorem prop107a : ExponentVanishingRankLeFive := by
  intro P q t δ ι _ _ z L Sy D x₀ hq ht hRS hL id1 hS id2
  refine ((delta_nonneg hq fun v => (ht v).2).eq_or_lt.resolve_right fun hδ => ?_).symm
  have q1 : ∀ v, 1 ≤ q v := fun v => by linarith [hq.1 v]
  have q0 : ∀ v, 0 < q v := fun v => by linarith [hq.1 v]
  have tb : ∀ v j, ‖trPow (t v) j‖ ≤ 5 * (q v ^ δ) ^ j := fun v j => by
    refine (norm_trPow_le _ _ j (ht v).2.2.2).trans ?_
    have : ((t v).card : ℝ) ≤ 5 := by exact_mod_cast (ht v).1
    have := q0 v
    gcongr
  have p4 : ∀ v, q v ^ (4 * δ) = (q v ^ δ) ^ 4 := fun v => by
    rw [mul_comm, Real.rpow_mul (q0 v).le]; exact_mod_cast Real.rpow_natCast _ 4
  have S1 : ∀ s, max (1 + 2 * δ) (4 * δ + 1 / 2) < s →
      Summable (logEulerSeriesTerm q (fun v j => ‖trPow (t v) j‖ ^ 4) s) := by
    intro s hs
    rw [max_lt_iff] at hs
    refine ser_summable hq (C := 5 ^ 4) (β := 4 * δ) (fun _ _ => by positivity) (fun v j => ?_) ?_ hs.2
    · rw [p4, ← pow_mul, mul_comm 4 j, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (tb v j) 4
    · refine ((hRS (s - 2 * δ) (by linarith [hs.1])).mul_left 25).of_nonneg_of_le
        (fun v => mul_nonneg (by positivity) (Real.rpow_pos_of_pos (q0 v) _).le) fun v => ?_
      have := q0 v
      have e : q v ^ (-(s - 2 * δ)) = (q v ^ δ) ^ 2 * q v ^ (-s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul this.le, ← Real.rpow_add this]
        congr 1; push_cast; ring
      have b := pow_le_pow_left₀ (norm_nonneg _) (tb v 1) 2
      rw [e]
      calc _ = ‖trPow (t v) 1‖ ^ 2 * (‖trPow (t v) 1‖ ^ 2 * q v ^ (-s)) := by ring
        _ ≤ (5 * (q v ^ δ) ^ 1) ^ 2 * (‖trPow (t v) 1‖ ^ 2 * q v ^ (-s)) := by gcongr
        _ = _ := by ring
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun i => -(z i).re
  have he : IsGreatest (Set.range fun i => -(z i).re) (-(z i0).re) :=
    ⟨⟨i0, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hi0 i⟩
  set x₁ := max x₀ (4 * δ + 2) with hx₁
  have l1 : x₀ ≤ x₁ := le_max_left _ _
  have l2 : 4 * δ + 2 ≤ x₁ := le_max_right _ _
  have A := abscissa (x₀ := x₁) q1 (fun _ _ => by positivity) hL he
    (S1 _ (max_lt (by linarith) (by linarith))) fun s hs => id1 s (by linarith)
  have S1' := S1 (1 + 4 * δ) (max_lt (by linarith) (by linarith))
  have hσ := (A _).1 S1'
  have c2 : ∀ v j, ‖trPow (t v) (2 * j)‖ ^ 2 ≤ 5 ^ 2 * (q v ^ (4 * δ)) ^ j := fun v j => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (tb v (2 * j)) 2).trans (le_of_eq ?_)
    rw [p4]; ring
  have S2 := landauExp P q (fun v j => ‖trPow (t v) (2 * j)‖ ^ 2) _ (1 + 2 * -(z i0).re) x₁ q1
    (fun _ _ => by positivity)
    (ser_summable hq (fun _ _ => by positivity) c2 (by
      refine ((hq.2.1 (x₁ - 4 * δ) (by linarith)).mul_left (5 ^ 2)).of_nonneg_of_le
        (fun v => mul_nonneg (by positivity) (Real.rpow_pos_of_pos (q0 v) _).le) fun v => ?_
      have := q0 v
      rw [neg_sub, sub_eq_add_neg, Real.rpow_add this, ← mul_assoc]
      gcongr
      simpa using c2 v 1) (by linarith))
    (DifferentiableOn.fun_finsetProd (u := univ) fun i _ => by
      have m : ∀ w : ℂ, 1 + 2 * -(z i0).re < w.re → 1 < (w + 2 * z i).re := fun w hw => by
        simp; linarith [hi0 i]
      exact (((hS i).1.comp (f := fun w => w + 2 * z i) (by fun_prop) m).pow 2).div
        ((hS i).2.1.comp (f := fun w => w + 2 * z i) (by fun_prop) m) fun w hw =>
          (hS i).2.2 _ (m w hw))
    (fun s hs => id2 s (by linarith)) _ hσ
  refine hq.2.2 (((((ser_first S1').add (ser_first S2)).mul_left 64).add
    ((hq.2.1 2 one_lt_two).mul_left (21 ^ δ⁻¹))).of_nonneg_of_le
    (fun v => inv_nonneg.2 (q0 v).le) fun v => ?_)
  have := q0 v
  rcases le_total 21 (q v ^ δ) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have a := traceLower5 _ _ (ht v).1 (ht v).2.1 (ht v).2.2 h
    rw [Real.rpow_neg this.le, Real.rpow_add this, Real.rpow_one, p4, ← add_mul, mul_one]
    have r0 : 0 < q v ^ δ := by positivity
    generalize q v ^ δ = r at *
    have b : (r ^ 2 / 8) ^ 2 ≤ ‖trPow (t v) 1‖ ^ 4 + ‖trPow (t v) 2‖ ^ 2 := by
      rcases le_max_iff.1 a with a | a
      · refine le_add_of_le_of_nonneg ((pow_le_pow_left₀ (by positivity) a 2).trans_eq ?_)
          (by positivity)
        ring
      · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (by positivity) a 2)
    calc (q v)⁻¹ = 64 * ((r ^ 2 / 8) ^ 2 * (q v * r ^ 4)⁻¹) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have a : q v ≤ 21 ^ δ⁻¹ := (Real.le_rpow_inv_iff_of_pos this.le (by norm_num) hδ).2 h
    calc (q v)⁻¹ = q v * q v ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg this.le, Real.rpow_two]; field_simp
      _ ≤ _ := by gcongr

end DirichletSeriesPositivity
end
