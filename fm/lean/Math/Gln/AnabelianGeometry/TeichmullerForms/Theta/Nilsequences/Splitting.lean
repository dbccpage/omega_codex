import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Components
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.ConvexHull
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.WienerLemma

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

variable {p : ℕ} [Fact p.Prime] {U X I : Type*} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [MeasurableSpace X]
  {ω : Curvature p U} {F G : U → ℂ} {Λ : Submodule ℚ (Dual ℚ_[p] U)} {P Q : (U → ℂ) → Prop} {H : X → U → ℂ}
  {μ : Measure X} [IsFiniteMeasure μ] {C : ℝ}

theorem hasBase_integral (hΛ : (Λ : Set (Dual ℚ_[p] U)).Countable) (hi : ∀ y, Integrable (H · y) μ)
    (hC : ∀ x y, ‖H x y‖ ≤ C) (h : ∀ᵐ x ∂μ, HasBase Λ ω (H x)) : HasBase Λ ω fun y => ∫ x, H x y ∂μ := by
  have := isCountablyGenerated_bohr hΛ
  simp only [hasBase_iff_tendsto] at h ⊢
  have := tendsto_integral_filter_of_dominated_convergence (fun _ => C + C)
    (.of_forall fun q => by exact (((hi _).const_mul _).sub (hi _)).1)
    (.of_forall fun q => .of_forall fun x => by exact norm_sub_le_of_le (by simp [hC]) (hC _ _)) (integrable_const _) h
  simpa only [weyl, integral_sub ((hi _).const_mul _) (hi _), integral_const_mul, integral_zero] using this

theorem isNilsequence_integral (hΛ : (Λ : Set (Dual ℚ_[p] U)).Countable) (hi : ∀ y, Integrable (H · y) μ)
    (hC : ∀ x y, ‖H x y‖ ≤ C) (h : ∀ᵐ x ∂μ, IsNilsequence ω (H x) ∧ HasBase Λ ω (H x)) :
    IsNilsequence ω fun y => ∫ x, H x y ∂μ :=
  ⟨⟨_, fun y => norm_integral_le_of_norm_le_const (.of_forall (hC · y))⟩,
    not_imp_comm.1 fun hω => funext fun y =>
      integral_eq_zero_of_ae (h.mono fun _ hx => congrFun (not_imp_comm.1 hx.1.isotropic hω) y),
    (hasBase_integral hΛ hi hC (h.mono fun _ => And.right)).mono le_top⟩

variable (p) in
def Splits (P : (U → ℂ) → Prop) (F : U → ℂ) : Prop := ∃ G, P G ∧ Negligible p fun y => F y - G y

theorem Splits.mono (hF : Splits p P F) (h : ∀ G, P G → Q G) : Splits p Q F := hF.imp fun G => .imp_left (h G)

theorem Splits.bounded_mul (hG : Splits p P G) (hF : Bounded F) (h : ∀ G, P G → Q fun y => F y * G y) :
    Splits p Q fun y => F y * G y :=
  let ⟨_, h₁, h₂⟩ := hG; ⟨_, h _ h₁, by simpa only [mul_sub] using h₂.bounded_mul hF⟩

theorem Negligible.splits (hF : Negligible p F) : Splits p (IsNil p) F :=
  ⟨_, (isNilsequence_zero 0).isNil, by simpa using hF⟩

theorem Splits.add (hF : Splits p (IsNil p) F) (hG : Splits p (IsNil p) G) : Splits p (IsNil p) fun y => F y + G y :=
  let ⟨_, h₁, h₂⟩ := hF
  let ⟨_, h₃, h₄⟩ := hG
  ⟨_, h₁.add h₃, by simpa only [add_sub_add_comm] using h₂.add h₄⟩

theorem Splits.sum {s : Finset I} {F : I → U → ℂ} (h : ∀ i ∈ s, Splits p (IsNil p) (F i)) :
    Splits p (IsNil p) fun y => ∑ i ∈ s, F i y := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => .add) negligible_zero.splits h

def IsBorel {Γ : Type*} (H : X → Γ → ℂ) : Prop := ∀ s, IsClosed s → MeasurableSet (H ⁻¹' s)

theorem IsBorel.map {Γ : Type*} {H : X → Γ → ℂ} (h : IsBorel H) (φ : (Γ → ℂ) → Γ → ℂ) (hφ : Continuous φ) :
    IsBorel fun x => φ (H x) := fun _ hs => h _ (hs.preimage hφ)

theorem IsBorel.measurable {Γ : Type*} {H : X → Γ → ℂ} (h : IsBorel H) (y : Γ) : Measurable (H · y) :=
  measurable_of_isClosed fun _ hs => h _ (hs.preimage (continuous_apply y))

variable [FiniteDimensional ℚ_[p] U]

theorem IsUniformLimit.splits (h : IsUniformLimit (Splits p P) F) (hP : ∀ G, P G → IsNil p G) :
    Splits p (IsUniformLimit P) F := by
  obtain ⟨L, hL⟩ := h.exists_approx (R := fun F G => P G ∧ Negligible p fun y => F y - G y)
    fun F G F' G' C h h' hb y => by
      have nil := (hP _ h.1).add ((hP _ h'.1).map continuous_neg)
      simp only [← sub_eq_add_neg] at nil
      have ht : Tendsto (fun y => F y - F' y - (G y - G' y)) (conull U) (𝓝 0) := by
        convert h.2.tendsto.sub h'.2.tendsto using 2 <;> ring
      simpa only [nil.nilPart_eq ht, mem_closedBall_zero_iff] using IsAlmostNil.nilPart_mem ⟨⟨_, hb⟩, _, nil, ht⟩
        Metric.isClosed_closedBall (.of_forall fun y => mem_closedBall_zero_iff.2 (hb y)) y
  refine ⟨L, fun ε hε => ?_, IsUniformLimit.negligible fun ε hε => ?_⟩ <;>
    obtain ⟨F', G, hG, h₁, h₂⟩ := hL _ (half_pos hε)
  · exact ⟨G, hG.1, fun y => by linarith [h₂ y]⟩
  · exact ⟨_, hG.2, fun y => by rw [sub_sub_sub_comm]; linarith [norm_sub_le_of_le (h₁ y) (h₂ y)]⟩

theorem IsUniformLimit.splits_isNilsequence (h : IsUniformLimit (Splits p (IsNilsequence ω)) F) :
    Splits p (IsNilsequence ω) F :=
  (h.splits fun _ h => h.isNil).mono fun _ h => h.isNilsequence

theorem splits_integral_character {ξ : X → U →L[ℚ_[p]] ℚ_[p]} {w : X → ℂ} (hξ : Measurable ξ) (hC : ∀ x, ‖ξ x‖ ≤ C)
    (hw : Measurable w) (hb : Bounded w) :
    Splits p (IsNilsequence (0 : Curvature p U)) fun y => ∫ x, w x * character (ξ x).toLinearMap y ∂μ := by
  let D := {b | 0 < μ (ξ ⁻¹' {b})}
  have hD : D.Countable := Measure.countable_meas_level_set_pos hξ
  have meas := hξ hD.measurableSet
  refine ⟨fun y => ∫ x in ξ ⁻¹' D, w x * character (ξ x).toLinearMap y ∂μ, ?_, ?_⟩
  · refine isNilsequence_integral (C := supNorm w) (countable_span (hD.image ContinuousLinearMap.toLinearMap))
      (integrable_mul_character hξ hw hb _) (fun x y => by simpa using hb.le_supNorm x) ?_
    filter_upwards [ae_restrict_mem meas] with x hx
    refine ⟨(isNilsequence_character _).const_mul _, .const_mul (hasBase_character ?_) _⟩
    exact Submodule.subset_span ⟨_, hx, rfl⟩
  simp only [← setIntegral_compl meas (integrable_mul_character hξ hw hb μ _)]
  refine negligible_integral_character hξ hC hw hb _ fun b => ?_
  by_cases h : b ∈ D
  · rw [Measure.restrict_apply' meas.compl, ← Set.preimage_compl, ← Set.preimage_inter]
    simp [Set.singleton_inter_eq_empty.2 (Set.notMem_compl_iff.2 h)]
  · exact Measure.absolutelyContinuous_restrict (nonpos_iff_eq_zero.1 (not_lt.1 h))

open scoped Pointwise in
variable (p U) in
theorem exists_convex_cover {ε : ℝ} (hε : 0 < ε) : ∃ A : ℕ → Set (U → ℂ), (∀ n, IsClosed (A n) ∧ Convex ℝ (A n)) ∧
    (∀ F, IsNilsequence (0 : Curvature p U) F → ∀ᶠ n in atTop, F ∈ A n) ∧
    ∀ n, ∀ F ∈ A n, ∃ G, Splits p (IsNilsequence (0 : Curvature p U)) G ∧ ∀ y, ‖F y - G y‖ ≤ ε := by
  have := FiniteDimensional.proper ℚ_[p] (U →L[ℚ_[p]] ℚ_[p])
  let g (n : ℕ) (k : Metric.closedBall (0 : ℂ) n × Metric.closedBall (0 : U →L[ℚ_[p]] ℚ_[p]) n) (y : U) :=
    k.1.1 * character k.2.1.toLinearMap y
  have hg (n) : Continuous (g n) := continuous_pi fun y =>
    continuous_fst.subtype_val.mul ((continuous_character_left y).comp continuous_snd.subtype_val)
  have char (c : ℂ) (ξ : Dual ℚ_[p] U) : ∀ᶠ n in atTop, c • character ξ ∈ convexHull ℝ (Set.range (g n)) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖c‖,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖LinearMap.toContinuousLinearMap ξ‖] with n h₁ h₂
    exact subset_convexHull _ _ ⟨(⟨_, mem_closedBall_zero_iff.2 h₁⟩, ⟨_, mem_closedBall_zero_iff.2 h₂⟩), rfl⟩
  have span (G) (hG : G ∈ Submodule.span ℂ (Set.range (character (p := p) (U := U)))) (c : ℂ) :
      ∀ᶠ n in atTop, c • G ∈ convexHull ℝ (Set.range (g n)) := by
    induction hG using Submodule.span_induction generalizing c with
    | mem _ h => obtain ⟨ξ, rfl⟩ := h; exact char c ξ
    | zero => simpa only [zero_smul, smul_zero] using char 0 0
    | add F G _ _ hF hG =>
      filter_upwards [hF (2 * c), hG (2 * c)] with n hF hG
      convert convex_convexHull ℝ _ hF hG one_half_pos.le one_half_pos.le (add_halves 1) using 1
      ext y; simp; ring
    | smul d F _ hF => simpa only [smul_smul] using hF (c * d)
  refine ⟨fun n => closure (convexHull ℝ (Set.range (g n))) + Set.univ.pi fun _ => Metric.closedBall 0 ε,
    fun n => ⟨((isCompact_hull (isCompact_range (hg n))).add
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)).isClosed,
      (convex_convexHull ℝ _).closure.add (convex_pi fun _ _ => convex_closedBall _ _)⟩, fun F hF => ?_, ?_⟩
  · obtain ⟨G, hG, hd⟩ := isNilsequence_zero_iff.1 hF ε hε
    exact (span G hG 1).mono fun n h =>
      ⟨_, subset_closure h, F - G, fun y _ => mem_closedBall_zero_iff.2 (hd y), by simp⟩
  · rintro n _ ⟨G, hG, E, hE, rfl⟩
    refine ⟨G, ?_, by simpa using hE⟩
    obtain ⟨ν, _, rfl⟩ := exists_integral_of_mem_hull (hg n) hG
    exact splits_integral_character measurable_snd.subtype_val (fun k => mem_closedBall_zero_iff.1 k.2.2)
      measurable_fst.subtype_val ⟨n, fun k => mem_closedBall_zero_iff.1 k.1.2⟩

theorem IsBorel.splits_zero (hH : IsBorel H) (hC : ∀ x y, ‖H x y‖ ≤ C)
    (h : ∀ᵐ x ∂μ, IsNilsequence (0 : Curvature p U) (H x)) :
    Splits p (IsNilsequence (0 : Curvature p U)) fun y => ∫ x, H x y ∂μ := by
  obtain rfl | _ := eq_zero_or_neZero μ
  · exact ⟨_, isNilsequence_zero _, by simpa using negligible_zero⟩
  simp only [← measure_smul_average μ, Complex.real_smul, average_eq']
  refine Splits.bounded_mul (P := IsNilsequence (0 : Curvature p U)) ?_ (bounded_const _) fun _ h => h.const_mul _
  replace h := Measure.ae_smul_measure h (μ Set.univ)⁻¹
  have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) := inferInstance
  generalize (μ Set.univ)⁻¹ • μ = ν at h this
  refine IsUniformLimit.splits_isNilsequence fun ε hε => ?_
  obtain ⟨A, hA, cover, near⟩ := exists_convex_cover p U (half_pos hε)
  have meas (n) := hH _ (hA n).1
  have hi (y) := Bounded.integrable ⟨C, (hC · y)⟩ (hH.measurable y) ν
  have lim := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop .empty (fun n => (meas n).compl)
      (h.mono fun x hx => (cover _ hx).mono fun n hn => by simpa))
  obtain ⟨n, h0, hn⟩ := ((cover _ (isNilsequence_zero _)).and
    ((lim.const_mul C).eventually_le_const (u := ε / 2) (by simpa))).exists
  obtain ⟨G, hG, hd⟩ := near n _ (integral_mem_of_convex ν (hA n).2 (hA n).1
    (G := fun x y => (H ⁻¹' A n).indicator (H · y) x) (fun y => (hi y).indicator (meas n))
    (.of_forall fun x => by by_cases hx : H x ∈ A n <;> simp [hx, h0]))
  refine ⟨G, hG, fun y => ?_⟩
  simpa [integral_indicator (meas n), setIntegral_compl (meas n) (hi y)] using norm_add_le_of_le
    ((norm_setIntegral_le_of_norm_le_const (measure_lt_top ν (H ⁻¹' A n)ᶜ) fun x _ => hC x y).trans hn) (hd y)

theorem IsBorel.splits (hH : IsBorel H) (hC : ∀ x y, ‖H x y‖ ≤ C) (h : ∀ᵐ x ∂μ, IsNilsequence ω (H x))
    (hF : IsNilsequence ω F) (h0 : F ≠ 0) : Splits p (IsNil p) fun y => ∫ x, H x y ∂μ := by
  obtain ⟨n, α, hα, h1⟩ := hF.exists_partition h0
  have key (r) := ((hH.map (fun G y => G y * conj (α r y)) (by fun_prop)).splits_zero
    (fun x y => norm_mul_le_of_le (hC x y) ((hα r).bounded.star.le_supNorm y))
    (h.mono fun x hx => hx.mul_star (hα r))).bounded_mul (Q := IsNil p) (hα r).bounded fun _ h => ((hα r).mul h).isNil
  simpa only [integral_mul_const, mul_left_comm (α _ _), ← Finset.mul_sum, h1, mul_one] using
    Splits.sum (s := .univ) fun r _ => key r

theorem IsBorel.measurableSet_zero (hH : IsBorel H) (h : ∀ x, IsNil p (H x)) :
    Measurable fun x => IsNilsequence (0 : Curvature p U) (H x) := by
  choose A hA cover near using fun k : ℕ => exists_convex_cover p U (Nat.one_div_pos_of_nat (n := k))
  suffices ∀ x, IsNilsequence (0 : Curvature p U) (H x) ↔ ∀ k, ∃ n, H x ∈ A k n by
    simp only [this]
    exact .forall fun k => .exists fun n => (hH _ (hA k n).1).mem
  refine fun x => ⟨fun hx k => (cover k _ hx).exists, fun hx => ?_⟩
  obtain ⟨G, hG, hn⟩ := IsUniformLimit.splits_isNilsequence (F := H x) (ω := (0 : Curvature p U)) fun ε hε =>
    let ⟨k, hk⟩ := exists_nat_one_div_lt hε
    let ⟨n, hn⟩ := hx k
    (near k n _ hn).imp fun G => .imp_right fun h y => (h y).trans hk.le
  rwa [← hG.isNil.nilPart_eq hn.tendsto, (h x).nilPart_eq (by simp)] at hG

theorem IsBorel.measurableSet (hH : IsBorel H) (h : ∀ x, IsNil p (H x)) (ω : Curvature p U) :
    MeasurableSet {x | IsNilsequence ω (H x)} := by
  by_cases! h0 : ∀ F, IsNilsequence ω F → F = 0
  · exact hH {F | IsNilsequence ω F} (Set.subsingleton_of_forall_eq 0 h0).isClosed
  obtain ⟨F, hF, h0⟩ := h0
  obtain ⟨n, α, hα, h1⟩ := hF.exists_partition h0
  have key (G) : IsNilsequence ω G ↔ ∀ r, IsNilsequence (0 : Curvature p U) fun y => G y * conj (α r y) :=
    ⟨fun h r => h.mul_star (hα r), fun h => by
      simpa only [mul_left_comm (α _ _), ← Finset.mul_sum, h1, mul_one, add_zero] using
        IsNilsequence.sum (s := .univ) fun r _ => (hα r).mul (h r)⟩
  simp only [key]
  exact measurable_mem.1 (.forall fun r => (hH.map (fun G y => G y * conj (α r y)) (by fun_prop)).measurableSet_zero
    fun x => (h x).mul (hα r).star.isNil)

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
