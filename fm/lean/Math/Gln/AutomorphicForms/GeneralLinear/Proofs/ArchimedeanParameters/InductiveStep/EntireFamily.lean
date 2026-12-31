import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Poles

open Filter Complex MeasureTheory Metric
open scoped Classical ENNReal Topology

namespace GeneralLinearForms.Proofs₂.EntireFamily
open GeneralLinearForms.ArchimedeanParameters

variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def IsContinuousEntireFamily (B : Set Y) (K : Y → ℂ → ℂ) : Prop := ContinuousOn (fun p : Y × ℂ => K p.1 p.2) (B ×ˢ Set.univ) ∧ ∀ y ∈ B, Differentiable ℂ (K y)

theorem isContinuousEntireFamily_deriv (B : Set Y) (hB : IsCompact B) (K : Y → ℂ → ℂ) (h : IsContinuousEntireFamily B K) : IsContinuousEntireFamily B fun y s => deriv (K y) s := by
  refine ⟨?_, fun y hy => ((h.2 y hy).contDiff (n := 2)).differentiable_deriv_two⟩
  rintro ⟨y₁, s₁⟩ ⟨hy₁, -⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hc : IsCompact (B ×ˢ closedBall s₁ 3) := hB.prod (isCompact_closedBall s₁ 3)
  have hu := hc.uniformContinuousOn_of_continuous (h.1.mono fun p hp => ⟨hp.1, Set.mem_univ _⟩)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (half_pos hε)
  have hcd : Continuous (deriv (K y₁)) := ((h.2 y₁ hy₁).contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.1 hcd s₁ (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, ?_⟩
  rintro ⟨y, s⟩ ⟨hy, -⟩ hd
  have hd1 : dist y y₁ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hd2 : dist s s₁ < δ₂ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hd3 : dist s s₁ < 1 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_right _ _))
  have dy := h.2 y hy
  have dy₁ := h.2 y₁ hy₁
  have e1 : deriv (fun z => K y z - K y₁ z) s = deriv (K y) s - deriv (K y₁) s := deriv_fun_sub (dy s) (dy₁ s)
  have c1 : ‖deriv (fun z => K y z - K y₁ z) s‖ ≤ ε / 2 / 1 :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (dy.sub dy₁).diffContOnCl fun z hz => by
      have hz1 : dist z s = 1 := hz
      have hz3 : z ∈ closedBall s₁ 3 := by rw [mem_closedBall]; linarith [dist_triangle z s s₁]
      have := h1 (y, z) ⟨hy, hz3⟩ (y₁, z) ⟨hy₁, hz3⟩ (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hd1)
      rw [dist_eq_norm] at this
      exact this.le
  show dist (deriv (K y) s) (deriv (K y₁) s₁) < ε
  have c2 := h2 s hd2
  rw [dist_eq_norm] at c2 ⊢
  calc ‖deriv (K y) s - deriv (K y₁) s₁‖ = ‖(deriv (K y) s - deriv (K y₁) s) + (deriv (K y₁) s - deriv (K y₁) s₁)‖ := by ring_nf
    _ ≤ ‖deriv (K y) s - deriv (K y₁) s‖ + ‖deriv (K y₁) s - deriv (K y₁) s₁‖ := norm_add_le _ _
    _ < ε := by rw [← e1]; linarith

theorem meas (l : Measure Y) (B : Set Y) (hB : IsCompact B) (K : Y → ℂ → ℂ) (h : IsContinuousEntireFamily B K) (w : Y → ℝ) (hw : Measurable w) (hs : ∀ y, w y ≠ 0 → y ∈ B) (s : ℂ) :
    AEStronglyMeasurable (fun y => (w y : ℂ) * K y s) l := by
  have e : (fun y => (w y : ℂ) * K y s) = B.indicator fun y => (w y : ℂ) * K y s := by
    funext y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have : w y = 0 := by by_contra hne; exact hy (hs y hne)
      rw [this]; simp
  rw [e, aestronglyMeasurable_indicator_iff hB.isClosed.measurableSet]
  refine (Complex.measurable_ofReal.comp hw).aestronglyMeasurable.mul ?_
  refine ContinuousOn.aestronglyMeasurable ?_ hB.isClosed.measurableSet
  exact h.1.comp (f := fun y : Y => (y, s)) (by fun_prop) fun y hy => ⟨hy, Set.mem_univ _⟩

theorem bdd (B : Set Y) (hB : IsCompact B) (K : Y → ℂ → ℂ) (h : IsContinuousEntireFamily B K) (s₀ : ℂ) : ∃ C, ∀ y ∈ B, ∀ s ∈ closedBall s₀ 1, ‖K y s‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hB.prod (isCompact_closedBall s₀ 1)).exists_bound_of_continuousOn (f := fun p : Y × ℂ => K p.1 p.2) (h.1.mono fun p hp => ⟨hp.1, Set.mem_univ _⟩)
  exact ⟨C, fun y hy s hs => hC (y, s) ⟨hy, hs⟩⟩

theorem dom (B : Set Y) (K : Y → ℂ → ℂ) (w : Y → ℝ) (hs : ∀ y, w y ≠ 0 → y ∈ B) (C : ℝ) (s : ℂ) (hC : ∀ y ∈ B, ‖K y s‖ ≤ C) (y : Y) : ‖(w y : ℂ) * K y s‖ ≤ C * |w y| := by
  by_cases hy : w y = 0
  · rw [hy]; simp
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC y (hs y hy)) (abs_nonneg _)

theorem hasDerivAt_integral_entireFamily (l : Measure Y) (B : Set Y) (hB : IsCompact B) (K : Y → ℂ → ℂ) (h : IsContinuousEntireFamily B K) (w : Y → ℝ) (hw : Measurable w) (hs : ∀ y, w y ≠ 0 → y ∈ B) (hi : Integrable w l) (s₀ : ℂ) :
    HasDerivAt (fun s => ∫ y, (w y : ℂ) * K y s ∂l) (∫ y, (w y : ℂ) * deriv (K y) s₀ ∂l) s₀ := by
  have h' := isContinuousEntireFamily_deriv B hB K h
  obtain ⟨C, hC⟩ := bdd B hB K h s₀
  obtain ⟨C', hC'⟩ := bdd B hB _ h' s₀
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := l) (F := fun s y => (w y : ℂ) * K y s) (F' := fun s y => (w y : ℂ) * deriv (K y) s) (x₀ := s₀) (s := ball s₀ 1)
    (bound := fun y => C' * |w y|) (ball_mem_nhds s₀ one_pos) (Eventually.of_forall fun s => meas l B hB K h w hw hs s) ?_ (meas l B hB _ h' w hw hs s₀) ?_ (hi.abs.const_mul C') ?_).2
  · exact (hi.abs.const_mul C).mono' (meas l B hB K h w hw hs s₀) (Eventually.of_forall fun y => dom B K w hs C s₀ (fun y hy => hC y hy s₀ (mem_closedBall_self zero_le_one)) y)
  · exact Eventually.of_forall fun y s hsb => dom B (fun y s => deriv (K y) s) w hs C' s (fun y hy => hC' y hy s (ball_subset_closedBall hsb)) y
  · refine Eventually.of_forall fun y s _ => ?_
    by_cases hy : w y = 0
    · simp only [hy, Complex.ofReal_zero, zero_mul]; exact hasDerivAt_const _ _
    · exact ((h.2 y (hs y hy)) s).hasDerivAt.const_mul _

theorem iteratedDeriv_integral_entireFamily (l : Measure Y) (B : Set Y) (hB : IsCompact B) (w : Y → ℝ) (hw : Measurable w) (hs : ∀ y, w y ≠ 0 → y ∈ B) (hi : Integrable w l) (j : ℕ) :
    ∀ K : Y → ℂ → ℂ, IsContinuousEntireFamily B K → IsContinuousEntireFamily B (fun y s => iteratedDeriv j (K y) s) ∧ iteratedDeriv j (fun s => ∫ y, (w y : ℂ) * K y s ∂l) = fun s => ∫ y, (w y : ℂ) * iteratedDeriv j (K y) s ∂l := by
  induction j with
  | zero => intro K h; simp only [iteratedDeriv_zero]; exact ⟨h, trivial⟩
  | succ j ih =>
    intro K h
    have h' := isContinuousEntireFamily_deriv B hB K h
    obtain ⟨a1, a2⟩ := ih _ h'
    have e : deriv (fun s => ∫ y, (w y : ℂ) * K y s ∂l) = fun s => ∫ y, (w y : ℂ) * deriv (K y) s ∂l :=
      funext fun s => (hasDerivAt_integral_entireFamily l B hB K h w hw hs hi s).deriv
    simp only [iteratedDeriv_succ']
    rw [e]
    exact ⟨a1, a2⟩

theorem main : WeightedIntegralOfEntireFamilyNonzero := by
  intro Y _ _ _ _ l U y₀ K s₁ hU hy₀ hK hd hord
  obtain ⟨ε₀, hε₀, hsub⟩ := Metric.isOpen_iff.1 hU y₀ hy₀
  set B : Set Y := closedBall y₀ (ε₀ / 2) with hBdef
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBU : B ⊆ U := fun y hy => hsub (lt_of_le_of_lt (mem_closedBall.1 hy) (half_lt_self hε₀))
  have h : IsContinuousEntireFamily B K := ⟨hK.mono fun p hp => ⟨hBU hp.1, Set.mem_univ _⟩, fun y hy => hd y (hBU hy)⟩
  have hy₀B : y₀ ∈ B := mem_closedBall_self (half_pos hε₀).le
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hord
  have an₀ : AnalyticAt ℂ (K y₀) s₁ := (hd y₀ hy₀).analyticAt s₁
  have hc₀ : iteratedDeriv j (K y₀) s₁ ≠ 0 := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero an₀).1 hj.symm).2
  have hcont : ContinuousOn (fun y => iteratedDeriv j (K y) s₁) B := by
    have := (iteratedDeriv_integral_entireFamily (0 : Measure Y) B hB (fun _ => 0) measurable_const (fun y hy => absurd rfl hy) (integrable_zero _ _ _) j K h).1.1
    exact this.comp (f := fun y : Y => (y, s₁)) (by fun_prop) fun y hy => ⟨hy, Set.mem_univ _⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 (hcont y₀ hy₀B) (‖iteratedDeriv j (K y₀) s₁‖ / 2) (half_pos (norm_pos_iff.2 hc₀))
  refine ⟨min δ (ε₀ / 2), lt_min hδ (half_pos hε₀), fun w hw hw0 hws hwi hwp => ?_⟩
  have hs : ∀ y, w y ≠ 0 → y ∈ B := fun y hy => mem_closedBall.2 (lt_of_lt_of_le (hws y hy) (min_le_right _ _)).le
  have hdG : Differentiable ℂ fun s => ∫ y, (w y : ℂ) * K y s ∂l := fun s => (hasDerivAt_integral_entireFamily l B hB K h w hw hs hwi s).differentiableAt
  refine ⟨hdG, ?_⟩
  rw [← hj]
  by_contra hlt
  rw [not_le] at hlt
  have hle : ((j + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun s => ∫ y, (w y : ℂ) * K y s ∂l) s₁ := by
    rw [Nat.cast_add, Nat.cast_one]; exact Order.add_one_le_of_lt hlt
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hdG.analyticAt s₁)).1 hle j (Nat.lt_succ_self j)
  obtain ⟨hH, hI⟩ := iteratedDeriv_integral_entireFamily l B hB w hw hs hwi j K h
  rw [hI] at hz
  set c : Y → ℂ := fun y => iteratedDeriv j (K y) s₁ with hcdef
  have hz' : ∫ y, (w y : ℂ) * c y ∂l = 0 := hz
  have bd : ∀ y, ‖(w y : ℂ) * (c y - c y₀)‖ ≤ ‖c y₀‖ / 2 * w y := by
    intro y
    by_cases hy : w y = 0
    · rw [hy]; simp
    · have h1 := hδ' (hs y hy) (lt_of_lt_of_le (hws y hy) (min_le_left _ _))
      rw [dist_eq_norm] at h1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 y), mul_comm]
      exact mul_le_mul_of_nonneg_right h1.le (hw0 y)
  have i1 : Integrable (fun y => (w y : ℂ) * c y) l := by
    obtain ⟨C, hC⟩ := bdd B hB _ hH s₁
    exact (hwi.abs.const_mul C).mono' (meas l B hB _ hH w hw hs s₁) (Eventually.of_forall fun y => dom B _ w hs C s₁ (fun y hy => hC y hy s₁ (mem_closedBall_self zero_le_one)) y)
  have i2 : Integrable (fun y => (w y : ℂ) * c y₀) l := hwi.ofReal.mul_const _
  have e1 : ∫ y, (w y : ℂ) * (c y - c y₀) ∂l = -((∫ y, w y ∂l : ℝ) * c y₀) := by
    have : (fun y => (w y : ℂ) * (c y - c y₀)) = fun y => (w y : ℂ) * c y - (w y : ℂ) * c y₀ := funext fun y => by ring
    rw [this, integral_sub i1 i2, hz', integral_mul_const, zero_sub]
    congr 2
    exact integral_ofReal
  have n1 := norm_integral_le_of_norm_le (hwi.const_mul (‖c y₀‖ / 2)) (Eventually.of_forall bd)
  rw [e1, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwp, integral_const_mul] at n1
  have p0 : 0 < ‖c y₀‖ := norm_pos_iff.2 hc₀
  nlinarith

end GeneralLinearForms.Proofs₂.EntireFamily
