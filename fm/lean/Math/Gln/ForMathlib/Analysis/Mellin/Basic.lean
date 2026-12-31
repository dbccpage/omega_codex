import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

open Complex MeasureTheory Set
open scoped ENNReal

theorem MeasureTheory.integrable_tsum_of_summable_integral_norm {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [Countable ι] [NormedAddCommGroup E] [CompleteSpace E] {F : ι → α → E}
    (integrable : ∀ i, Integrable (F i) μ) (summable : Summable fun i => ∫ x, ‖F i x‖ ∂μ) :
    Integrable (fun x => ∑' i, F i x) μ := by
  refine ⟨.tsum fun i => (integrable i).aestronglyMeasurable, ?_⟩
  calc ∫⁻ x, ‖∑' i, F i x‖ₑ ∂μ
      ≤ ∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ := lintegral_mono fun x => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ := lintegral_tsum fun i => (integrable i).aestronglyMeasurable.enorm
    _ = ∑' i, ENNReal.ofReal (∫ x, ‖F i x‖ ∂μ) :=
        tsum_congr fun i => (ofReal_integral_norm_eq_lintegral_enorm (integrable i)).symm
    _ < ⊤ := summable.tsum_ofReal_lt_top

theorem MeasureTheory.Integrable.tsum_mul_comp_add {ι E : Type*} [Countable ι] [AddGroup E]
    [MeasurableSpace E] [MeasurableAdd E] {μ : Measure E} [μ.IsAddLeftInvariant] {W : E → ℂ}
    (hW : Integrable W μ) {a : ι → ℂ} (ha : Summable a) (v : ι → E) :
    Integrable (fun u => ∑' i, a i * W (v i + u)) μ ∧
      ∫ u, ∑' i, a i * W (v i + u) ∂μ = (∑' i, a i) * ∫ u, W u ∂μ := by
  have integrable (i) := (hW.comp_add_left (v i)).const_mul (a i)
  have summable : Summable fun i => ∫ u, ‖a i * W (v i + u)‖ ∂μ := by
    simpa [integral_const_mul, integral_add_left_eq_self (‖W ·‖)] using ha.norm.mul_right _
  refine ⟨integrable_tsum_of_summable_integral_norm integrable summable, ?_⟩
  simp [← integral_tsum_of_summable_integral_norm integrable summable, integral_const_mul,
    integral_add_left_eq_self, tsum_mul_right]

theorem MeasureTheory.Integrable.tsum_comp_of_sum_map_eq {α β ι E : Type*} [MeasurableSpace α]
    [MeasurableSpace β]
    [Countable ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α}
    {ρ : Measure β} {f : β → E} (hf : Integrable f ρ) {T : ι → α → β}
    (hT : ∀ i, MeasurableEmbedding (T i)) (tiling : (Measure.sum fun i => μ.map (T i)) = ρ) :
    Integrable (fun x => ∑' i, f (T i x)) μ ∧ ∫ x, ∑' i, f (T i x) ∂μ = ∫ y, f y ∂ρ := by
  subst tiling
  have integrable (i) : Integrable (f <| T i ·) μ :=
    (hT i).integrable_map_iff.1 (hf.mono_measure (Measure.le_sum (μ.map <| T ·) i))
  have summable : Summable fun i => ∫ x, ‖f (T i x)‖ ∂μ :=
    (hasSum_integral_measure hf.norm).summable.congr fun i => (hT i).integral_map _
  refine ⟨integrable_tsum_of_summable_integral_norm integrable summable, ?_⟩
  rw [← integral_tsum_of_summable_integral_norm integrable summable, integral_sum_measure hf]
  exact tsum_congr fun i => ((hT i).integral_map f).symm

section Quotient

variable {Γ A : Type*} [AddCommGroup Γ] [AddCommGroup A] (p : Γ →+ A)

noncomputable def AddMonoidHom.periodize {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (g : A → E) : A ⧸ p.range → E :=
  Quotient.lift (fun a => ∑' γ, g (p γ + a)) fun a b same => by
    obtain ⟨γ, eq⟩ := QuotientAddGroup.leftRel_apply.1 same
    simp [← (Equiv.addRight γ).tsum_eq fun γ => g (p γ + a), eq, add_assoc]

theorem AddMonoidHom.periodize_mul (g : A → ℂ) (F : A ⧸ p.range → ℂ) :
    p.periodize (fun a => g a * F a) = p.periodize g * F :=
  funext <| Quotient.ind fun a => by
    simp [periodize, tsum_mul_right, (QuotientAddGroup.eq_zero_iff _).2, QuotientAddGroup.mk]

variable [MeasurableSpace A] [MeasurableAdd A] [MeasurableNeg A] {H : AddSubgroup A}

open QuotientAddGroup (measurable_coe)

attribute [fun_prop] measurable_coe

instance instMeasurableAddQuotientAddSubgroup : MeasurableAdd (A ⧸ H) where
  measurable_const_add := Quotient.ind fun b =>
    measurable_from_quotient.2 (measurable_coe.comp (measurable_const_add b))
  measurable_add_const := Quotient.ind fun b =>
    measurable_from_quotient.2 (measurable_coe.comp (measurable_add_const b))

instance instMeasurableNegQuotientAddSubgroup : MeasurableNeg (A ⧸ H) :=
  ⟨measurable_from_quotient.2 (measurable_coe.comp measurable_neg)⟩

omit [AddCommGroup Γ] in
theorem MeasureTheory.sum_map_add_withDensity_of_tsum_eq_one [Countable Γ] (μ : Measure A)
    [μ.IsAddLeftInvariant]
    {h : A → ℝ≥0∞} (hh : Measurable h) {v : Γ → A} (unity : ∀ a, ∑' γ, h (a - v γ) = 1) :
    (Measure.sum fun γ => (μ.withDensity h).map (· + v γ)) = μ :=
  Measure.ext_of_lintegral _ fun g hg =>
    calc _ = ∑' γ, ∫⁻ a, h (a - v γ) * g a ∂μ := by
          refine (lintegral_sum_measure ..).trans (tsum_congr fun γ => ?_)
          rw [lintegral_map hg (by fun_prop),
            lintegral_withDensity_eq_lintegral_mul _ hh (by fun_prop),
            ← lintegral_sub_right_eq_self _ (v γ)]
          simp
      _ = ∫⁻ a, (∑' γ, h (a - v γ)) * g a ∂μ := by
          rw [← lintegral_tsum (by fun_prop)]
          simp only [ENNReal.tsum_mul_right]
      _ = _ := by simp only [unity, one_mul]

theorem AddMonoidHom.exists_invariant_measure_integral_periodize [Countable Γ] (μ : Measure A)
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f : A → ℂ} (hf : Measurable f)
    (summable : ∀ a, Summable fun γ => f (p γ + a)) (ne : ∀ a, ∃ γ, f (p γ + a) ≠ 0) :
    ∃ ν : Measure (A ⧸ p.range), ν.IsAddLeftInvariant ∧ ν.IsNegInvariant ∧
      ∀ g : A → ℂ, Measurable g → Integrable g μ →
        Integrable (p.periodize g) ν ∧ ∫ x, p.periodize g x ∂ν = ∫ a, g a ∂μ := by
  let h (a : A) := ‖f a‖ₑ * (p.periodize (‖f ·‖ₑ) a)⁻¹
  have hh : Measurable h := hf.enorm.mul (Measurable.tsum (by fun_prop)).inv
  have periodic (γ) (a : A) : (p γ + a : A) = (a : A ⧸ p.range) := by simp
  have unity (a : A) : ∑' γ, h (a - p γ) = 1 := by
    simp only [h, sub_eq_neg_add, ← map_neg, periodic, ENNReal.tsum_mul_right,
      tsum_comp_neg fun γ => ‖f (p γ + a)‖ₑ]
    exact ENNReal.mul_inv_cancel (by simpa using ne a)
      (tsum_enorm_ne_top_iff_summable_norm.2 (summable a).norm)
  let ρ := μ.withDensity h
  have tiling : (Measure.sum fun γ => ρ.map (p γ + ·)) = μ := by
    simpa only [add_comm] using sum_map_add_withDensity_of_tsum_eq_one μ hh unity
  let ν : Measure (A ⧸ p.range) := ρ.map (↑)
  have reflect (b : A) : MeasurePreserving ((b : A ⧸ p.range) - ·) ν ν := by
    refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun F hF => ?_⟩
    calc ∫⁻ x, F x ∂ν.map ((b : A ⧸ p.range) - ·)
      _ = ∫⁻ a, F (b - a) ∂ρ := by
          rw [lintegral_map hF (by fun_prop), lintegral_map (by fun_prop) measurable_coe]
      _ = ∫⁻ a, h a * F (b - a) ∂μ := lintegral_withDensity_eq_lintegral_mul μ hh (by fun_prop)
      _ = ∫⁻ a, h (b - a) * F a ∂μ := by simp [← lintegral_sub_left_eq_self (fun a => h a * _) b]
      _ = ∑' γ, ∫⁻ a, h (b - a - p γ) * F a ∂ρ := by
          rw [← tiling, lintegral_sum_measure]
          simp (disch := fun_prop) only [lintegral_map, periodic, sub_add_eq_sub_sub_swap]
      _ = ∫⁻ a, ∑' γ, h (b - a - p γ) * F a ∂ρ := (lintegral_tsum (by fun_prop)).symm
      _ = ∫⁻ a, F a ∂ρ := by simp only [ENNReal.tsum_mul_right, unity, one_mul]
      _ = ∫⁻ x, F x ∂ν := (lintegral_map hF measurable_coe).symm
  have neg : MeasurePreserving Neg.neg ν ν := by simpa using reflect 0
  have add (b : A) : ν.map ((b : A ⧸ p.range) + ·) = ν := by
    simpa [Function.comp_def] using ((reflect b).comp neg).map_eq
  refine ⟨ν, ⟨Quotient.ind add⟩, ⟨neg.map_eq⟩, fun g hg integrable => ?_⟩
  have measurable : AEStronglyMeasurable (p.periodize g) ν :=
    (measurable_from_quotient.2 (.tsum (by fun_prop))).aestronglyMeasurable
  rw [integrable_map_measure measurable (by fun_prop), integral_map (by fun_prop) measurable]
  exact integrable.tsum_comp_of_sum_map_eq (fun γ => measurableEmbedding_addLeft _) tiling

end Quotient

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {X : α → ℝ} {φ : α → ℂ} {s : ℂ} {a b : ℝ}

theorem Complex.norm_exp_mul_le (hs : s.re ∈ Icc a b) (t : ℝ) :
    ‖exp (s * t)‖ ≤ ‖exp (a * t)‖ + ‖exp (b * t)‖ := by
  simp only [norm_exp, re_mul_ofReal, ofReal_re]
  obtain nonneg | nonpos := le_total 0 t
  · exact le_add_of_nonneg_of_le (by positivity) (by grw [hs.2])
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by nlinarith [hs.1])) (by positivity)

theorem norm_integral_mul_exp_le (ha : Integrable (fun u => φ u * exp (a * X u)) ν)
    (hb : Integrable (fun u => φ u * exp (b * X u)) ν) (hs : s.re ∈ Icc a b) :
    ‖∫ u, φ u * exp (s * X u) ∂ν‖ ≤
      max (∫ u, ‖φ u * exp (a * X u)‖ ∂ν) (∫ u, ‖φ u * exp (b * X u)‖ ∂ν) := by
  obtain ⟨p, q, hp, hq, one, eq⟩ := Icc_subset_segment hs
  let F (z : ℂ) (u) := ‖φ u * exp (z * X u)‖
  have convex (u) : F s u ≤ p * F a u + q * F b u := by
    have le := convexOn_exp.2 (mem_univ (a * X u)) (mem_univ (b * X u)) hp hq one
    simpa [F, norm_exp, ← eq, add_mul, mul_add, mul_assoc, mul_left_comm ‖φ u‖]
      using mul_le_mul_of_nonneg_left le (norm_nonneg (φ u))
  have left := ha.norm.const_mul p
  have right := hb.norm.const_mul q
  grw [norm_integral_le_of_norm_le (left.add right) (.of_forall convex), integral_add' left right,
    integral_const_mul, integral_const_mul]
  exact Convex.combo_le_max _ _ hp hq one

variable (hX : Measurable X)
include hX

theorem aestronglyMeasurable_of_mul_exp (hφ : Integrable (fun u => φ u * exp (s * X u)) ν) :
    AEStronglyMeasurable φ ν := by
  simpa [mul_assoc, ← exp_add] using hφ.1.fun_mul (g := fun u => exp (-(s * X u))) (by fun_prop)

theorem hasDerivAt_integral_mul_exp (ha : Integrable (fun u => φ u * exp (a * X u)) ν)
    (hb : Integrable (fun u => φ u * exp (b * X u)) ν) (hs : s.re ∈ Ioo a b) :
    Integrable (fun u => φ u * exp (s * X u) * X u) ν ∧
      HasDerivAt (fun s => ∫ u, φ u * exp (s * X u) ∂ν) (∫ u, φ u * exp (s * X u) * X u ∂ν) s := by
  let F (z : ℂ) (u) := φ u * exp (z * X u)
  obtain ⟨r, pos, inside : _ ⊆ re ⁻¹' Icc a b⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (continuous_re.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have le (u) {z} (hz : z ∈ Metric.closedBall s r) : ‖F z u‖ ≤ ‖F a u‖ + ‖F b u‖ := by
    grw [norm_mul, norm_mul, norm_mul, norm_exp_mul_le (inside hz), mul_add]
  have measurable (z) : AEStronglyMeasurable (F z) ν :=
    (aestronglyMeasurable_of_mul_exp hX ha).mul (by fun_prop)
  have derivative (u z) : HasDerivAt (F · u) (F z u * X u) z := by
    simpa [F, mul_assoc] using (hasDerivAt_mul_const (X u : ℂ)).cexp.const_mul (φ u)
  have cauchy (u z) (hz : z ∈ Metric.ball s (r / 2)) :
      ‖F z u * X u‖ ≤ (‖F a u‖ + ‖F b u‖) / (r / 2) := by
    rw [← (derivative u z).deriv]
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos pos)
      (Differentiable.diffContOnCl (by fun_prop)) fun w (hw : dist w z = r / 2) => le u ?_
    grw [Metric.mem_closedBall, dist_triangle w z s, hw, Metric.mem_ball.1 hz, add_halves]
  have ends : Integrable (fun u => ‖F a u‖ + ‖F b u‖) ν := ha.norm.add hb.norm
  have integrable : Integrable (F s) ν :=
    ends.mono' (measurable s) (.of_forall fun u => le u (Metric.mem_closedBall_self pos.le))
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s (half_pos pos))
    (hF_meas := .of_forall measurable) integrable (hF'_meas := (measurable s).mul (by fun_prop))
    (h_bound := .of_forall cauchy) (ends.div_const _) (.of_forall fun u z _ => derivative u z)

theorem differentiable_integral_mul_exp
    (right : ∀ s : ℂ, 1 < s.re → Integrable (fun u => φ u * exp (s * X u)) ν)
    (left : ∀ s : ℂ, 1 < s.re → Integrable (fun u => φ u * exp ((1 - s) * X u)) ν) :
    Differentiable ℂ fun s => ∫ u, φ u * exp (s * X u) ∂ν := fun s =>
  have large : 1 < |s.re| + 2 := by grind
  (hasDerivAt_integral_mul_exp hX (a := 1 - (|s.re| + 2))
    (by simpa using left (|s.re| + 2 : ℝ) large) (right _ large) (by grind)).2.differentiableAt
