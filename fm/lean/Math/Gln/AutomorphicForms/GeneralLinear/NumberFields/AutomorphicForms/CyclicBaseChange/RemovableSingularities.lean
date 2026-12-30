import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.Steps

open Filter Complex Topology Set
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Cyclic.Strip
variable {f f' : ℂ → ℂ} {s : ℂ} {c c' : ℝ}

def Bd (f : ℂ → ℂ) (s : ℂ) (c : ℝ) : Prop := ∃ g, AnalyticAt ℂ g s ∧ f =ᶠ[𝓝[≠] s] g ∧ ‖g s‖ ≤ c
def ex (f : ℂ → ℂ) (s : ℂ) : ℂ := limUnder (𝓝[≠] s) f
def rf (f : ℂ → ℂ) (s : ℂ) : ℂ := conj (f (conj (1 - s)))
def HasIsolatedZeros (f : ℂ → ℂ) : Prop := ∀ s, ∀ᶠ w in 𝓝[≠] s, f w ≠ 0

theorem tend {X : Type} [TopologicalSpace X] {φ : X → ℂ} (h : Continuous φ) (i : Function.Injective φ) (x : X) :
    Tendsto φ (𝓝[≠] x) (𝓝[≠] φ x) := h.continuousWithinAt.tendsto_nhdsWithin fun _ hw e => hw (i e)
theorem tendsto_conj_one_sub_punctured (s : ℂ) : Tendsto (fun w => conj (1 - w)) (𝓝[≠] s) (𝓝[≠] conj (1 - s)) :=
  tend (φ := fun w => conj (1 - w)) (by fun_prop) (fun _ _ e => sub_right_injective (star_injective e)) s
theorem tend_add (d s : ℂ) : Tendsto (· + d) (𝓝[≠] s) (𝓝[≠] (s + d)) := tend (by fun_prop) (add_left_injective d) s

theorem analyticAt_rf (h : AnalyticAt ℂ f (conj (1 - s))) : AnalyticAt ℂ (rf f) s := by
  rw [analyticAt_iff_eventually_differentiableAt] at h ⊢
  have t : Tendsto (fun w => conj (1 - w)) (𝓝 s) (𝓝 (conj (1 - s))) := Continuous.tendsto (by fun_prop) s
  filter_upwards [t.eventually h] with w hw
  have := hw.conj_conj
  rw [conj_conj] at this
  exact this.comp w (f := fun w => 1 - w) (by fun_prop)

theorem nz (h : Differentiable ℂ f) (h0 : f s ≠ 0) : HasIsolatedZeros f := fun z =>
  (h.analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e =>
    h0 ((analyticOnNhd_univ_iff_differentiable.2 h).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z) e (mem_univ s))
theorem HasIsolatedZeros.rf (h : HasIsolatedZeros f) : HasIsolatedZeros (rf f) := fun s => ((tendsto_conj_one_sub_punctured s).eventually (h _)).mono fun _ e => by simpa [Strip.rf] using e
theorem HasIsolatedZeros.add (h : HasIsolatedZeros f) (d s : ℂ) : ∀ᶠ w in 𝓝[≠] s, f (w + d) ≠ 0 := (tend_add d s).eventually (h _)

theorem bd_of (h : AnalyticAt ℂ f s) (hc : ‖f s‖ ≤ c) : Bd f s c := ⟨f, h, .rfl, hc⟩
theorem Bd.mono (h : Bd f s c) (hc : c ≤ c') : Bd f s c' := h.imp fun _ e => ⟨e.1, e.2.1, e.2.2.trans hc⟩
theorem Bd.congr (h : Bd f s c) (e : f' =ᶠ[𝓝[≠] s] f) : Bd f' s c := h.imp fun _ a => ⟨a.1, e.trans a.2.1, a.2.2⟩
theorem Bd.nonneg (h : Bd f s c) : 0 ≤ c := h.elim fun _ a => (norm_nonneg _).trans a.2.2
theorem Bd.mul (h : Bd f s c) (h' : Bd f' s c') : Bd (f * f') s (c * c') := by
  obtain ⟨g, a, b, d⟩ := h
  obtain ⟨g', a', b', d'⟩ := h'
  exact ⟨g * g', a.mul a', b.mul b', norm_mul_le_of_le d d'⟩
theorem Bd.rf (h : Bd f (conj (1 - s)) c) : Bd (rf f) s c := by
  obtain ⟨g, a, b, d⟩ := h
  exact ⟨Strip.rf g, analyticAt_rf a, ((tendsto_conj_one_sub_punctured s).eventually b).mono fun _ e => congrArg conj e, by simpa [Strip.rf] using d⟩
theorem Bd.add {d : ℂ} (h : Bd f (s + d) c) : Bd (fun w => f (w + d)) s c := by
  obtain ⟨g, a, b, e⟩ := h
  exact ⟨fun w => g (w + d), a.comp (f := (· + d)) (by fun_prop), (tend_add d s).eventually b, e⟩

theorem Bd.ex (h : Bd f s c) : AnalyticAt ℂ (ex f) s ∧ f =ᶠ[𝓝[≠] s] ex f ∧ ‖ex f s‖ ≤ c := by
  obtain ⟨g, a, b, d⟩ := h
  have e : g =ᶠ[𝓝 s] Strip.ex f := by
    filter_upwards [a.eventually_analyticAt, eventually_nhds_nhdsWithin.2 b] with w hw e
    refine (Tendsto.limUnder_eq ((hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm ?_))).symm
    by_cases i : w = s
    · exact i ▸ b
    · rw [nhdsWithin_eq_nhds.2 (compl_singleton_mem_nhds i)] at e
      exact e.filter_mono nhdsWithin_le_nhds
  exact ⟨a.congr e, b.trans (e.filter_mono nhdsWithin_le_nhds), e.eq_of_nhds ▸ d⟩
theorem Bd.le (h : Bd f s c) (hc : ‖Strip.ex f s‖ ≤ c') : Bd f s c' := ⟨_, h.ex.1, h.ex.2.1, hc⟩

theorem Bd.line (h : Bd f s c) (hc : ∀ w : ℂ, w.re = s.re → ‖f w‖ ≤ c') : Bd f s c' := by
  obtain ⟨g, a, b, -⟩ := h
  have t := tend (φ := fun t : ℝ => s + t * I) (by fun_prop) (fun x y e => by simpa using e) 0
  simp only [ofReal_zero, zero_mul, add_zero] at t
  exact ⟨g, a, b, le_of_tendsto' (((a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' b.symm).comp t).norm fun x => hc _ (by simp)⟩

theorem iter {d A Y : ℝ} (h : ∀ (s : ℂ) c, Y ≤ s.im → Bd f (s + d) c → Bd f s (A * c)) (j : ℕ) :
    ∀ (s : ℂ) c, Y ≤ s.im → Bd f (s + j * d) c → Bd f s (A ^ j * c) := by
  induction j with
  | zero => intro s c _ e; simpa using e
  | succ j ih =>
    intro s c y e
    rw [pow_succ', mul_assoc]
    exact h s _ y (ih _ _ (by simpa using y) (by convert e using 1; push_cast; ring))

theorem maximum_principle_mul_extension {U : Set ℂ} {m : ℂ → ℂ} (hU : Bornology.IsBounded U) (hm : Differentiable ℂ m) (h : ∀ z ∈ closure U, ∃ c, Bd f z c)
    (hc : ∀ z ∈ frontier U, ‖m z‖ * ‖ex f z‖ ≤ c) (hs : s ∈ closure U) : ‖m s‖ * ‖ex f s‖ ≤ c := by
  simp only [← norm_mul] at hc ⊢
  exact norm_le_of_forall_mem_frontier_norm_le (f := fun z => m z * ex f z) hU (DifferentiableOn.diffContOnCl fun z hz =>
    ((hm z).mul (h z hz).choose_spec.ex.1.differentiableAt).differentiableWithinAt) hc hs

theorem half {a b Y C M : ℝ} {N : ℕ} (ab : a < b) (Y0 : 0 ≤ Y) (h : ∀ s : ℂ, s.re ∈ Icc a b → Y ≤ s.im → Bd f s (C * (1 + s.im) ^ N))
    (hM : ∀ s : ℂ, s.re = a ∨ s.re = b → Y ≤ s.im → Bd f s M) : ∃ M', ∀ s : ℂ, s.re ∈ Icc a b → Y < s.im → Bd f s M' := by
  refine ⟨Real.exp 1 * max 1 (max M (C * (1 + Y) ^ N)), fun s x y => (h s x y.le).le ?_⟩
  have y0 : 0 < s.im := Y0.trans_lt y
  have t := (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N _ (inv_pos.2 y0)).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul
    (C * Real.exp s.im⁻¹)).eventually_le_const (show _ < (1 : ℝ) by simp)
  obtain ⟨T, hT, sT⟩ := (t.and (eventually_ge_atTop s.im)).exists
  have YT := y.trans_le sT
  have n (z : ℂ) : ‖cexp (z * (s.im⁻¹ : ℝ) * I)‖ = Real.exp (-(s.im⁻¹ * z.im)) := by rw [norm_exp]; simp [mul_comm]
  have n1 (z : ℂ) (hz : Y ≤ z.im) {c : ℝ} (e : Bd f z c) : Real.exp (-(s.im⁻¹ * z.im)) * ‖ex f z‖ ≤ c :=
    (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (inv_pos.2 y0).le (Y0.trans hz))))).trans e.ex.2.2
  have := maximum_principle_mul_extension (f := f) (s := s) (c := max 1 (max M (C * (1 + Y) ^ N))) (m := fun z => cexp (z * (s.im⁻¹ : ℝ) * I))
    ((Metric.isBounded_Icc a b).reProdIm (Metric.isBounded_Icc Y T)) (by fun_prop)
  simp only [n, closure_reProdIm, frontier_reProdIm, closure_Icc, frontier_Icc ab.le, frontier_Icc YT.le, mem_reProdIm, mem_union] at this
  have := this (fun z hz => ⟨_, h z hz.1 hz.2.1⟩) ?_ ⟨x, y.le, sT⟩
  · rwa [inv_mul_cancel₀ y0.ne', Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos 1)] at this
  rintro z (⟨zx, zy | zy⟩ | ⟨zx, zy⟩)
  · exact (n1 z zy.ge (zy ▸ h z zx zy.ge)).trans (le_max_of_le_right (le_max_right _ _))
  · rw [mem_singleton_iff] at zy
    refine le_max_of_le_left (le_trans (mul_le_mul_of_nonneg_left (h z zx (zy ▸ YT.le)).ex.2.2 (Real.exp_pos _).le) (le_of_eq_of_le ?_ hT))
    have : Real.exp (-(s.im⁻¹ * T)) = Real.exp s.im⁻¹ * Real.exp (-s.im⁻¹ * (1 + T)) := by rw [← Real.exp_add]; ring_nf
    simp only [zy, this, Function.comp, id, Real.rpow_natCast]; ring
  · exact (n1 z zy.1 (hM z zx zy.1)).trans (le_max_of_le_right (le_max_left _ _))

theorem disc {R Y C : ℝ} {N : ℕ} (h : ∀ s : ℂ, s.re = 1 / 2 → Y < s.im → ∃ c, Bd f s c)
    (hC : ∀ s : ℂ, |s.re| < R + 2 → s.re ≠ 1 / 2 → Y < s.im → Bd f s (C * (1 + |s.re - 1 / 2|⁻¹) ^ N)) (R0 : 0 ≤ R) (C0 : 0 ≤ C)
    (x : |s.re| < R) (y : Y + 1 < s.im) : Bd f s (C * 4 ^ (N + 1)) := by
  by_cases i : 1 ≤ |s.re - 1 / 2|
  · refine (hC s (by linarith) (fun e => by norm_num [e] at i) (by linarith)).mono (mul_le_mul_of_nonneg_left ?_ C0)
    exact (pow_le_pow_left₀ (by positivity) (by linarith [inv_le_one_of_one_le₀ i]) N).trans (pow_le_pow_right₀ (by norm_num) N.le_succ)
  set o : ℂ := 1 / 2 + s.im * I with ho
  have k (z : ℂ) (hz : ‖z - o‖ ≤ 1) : |z.re - 1 / 2| ≤ 1 ∧ |z.re| < R + 2 ∧ Y < z.im := by
    have a : |z.re - 1 / 2| ≤ 1 := by simpa [ho] using (abs_re_le_norm _).trans hz
    have b : |z.im - s.im| ≤ 1 := by simpa [ho] using (abs_im_le_norm _).trans hz
    exact ⟨a, abs_lt.2 ⟨by linarith [(abs_le.1 a).1], by linarith [(abs_le.1 a).2]⟩, by linarith [(abs_le.1 b).1]⟩
  have k' (z : ℂ) (hz : ‖z - o‖ ≤ 1) : ∃ c, Bd f z c :=
    (em (z.re = 1 / 2)).elim (h z · (k z hz).2.2) fun e => ⟨_, hC z (k z hz).2.1 e (k z hz).2.2⟩
  have so : s - o = (s.re - 1 / 2 : ℝ) := by apply Complex.ext <;> simp [ho]
  have s1 : ‖s - o‖ ≤ 1 := by rw [so, norm_real]; exact (not_le.1 i).le
  have := maximum_principle_mul_extension (f := f) (s := s) (c := C * 4 ^ (N + 1)) (m := fun z => (1 + (z - o) ^ 2) ^ (N + 1)) (Metric.isBounded_closedBall (x := o) (r := 1)) (by fun_prop)
  simp only [Metric.isClosed_closedBall.closure_eq, frontier_closedBall o one_ne_zero, mem_closedBall_iff_norm, mem_sphere_iff_norm, norm_pow] at this
  refine (k' s s1).choose_spec.le (le_trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ?_)) (this k' (fun z hz => ?_) s1))
  · rw [so]; norm_cast; exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_abs_self _)
  have e : ‖1 + (z - o) ^ 2‖ = 2 * |z.re - 1 / 2| := by
    have : 1 + (z - o) ^ 2 = (z - o) * ((z - o) + conj (z - o)) := by rw [mul_add, mul_conj', hz]; simp [sq, add_comm]
    rw [this, norm_mul, hz, add_conj, norm_real]; simp [ho]
  rw [e]
  by_cases j : z.re = 1 / 2
  · simp only [j, sub_self, abs_zero, mul_zero, zero_pow N.succ_ne_zero, zero_mul]; positivity
  obtain ⟨a, b, d⟩ := k z hz.le
  have p : 0 < |z.re - 1 / 2| := abs_pos.2 (sub_ne_zero.2 j)
  have := (hC z b j d).ex.2.2
  generalize |z.re - 1 / 2| = t at *
  calc _ ≤ (2 * t) ^ (N + 1) * (C * (1 + t⁻¹) ^ N) := by gcongr
    _ = C * ((2 * t + 2) ^ N * (2 * t)) := by rw [show 2 * t + 2 = 2 * t * (1 + t⁻¹) by field_simp, mul_pow (2 * t)]; ring
    _ ≤ C * (4 ^ N * 4) := by gcongr <;> linarith
end GeneralLinearForms.Cyclic.Strip
