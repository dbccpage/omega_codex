import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Diffuse

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

variable {p : ℕ} [Fact p.Prime] {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [MeasurableSpace X]

section metric
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {K : Set E} {r : ℝ}

theorem exists_simpleFunc_dist_lt (hK : IsCompact K) (hne : K.Nonempty) (hr : 0 < r) :
    ∃ φ : SimpleFunc E E, (∀ x, φ x ∈ K) ∧ ∀ x ∈ K, dist x (φ x) < r := by
  classical
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun a _ => Metric.ball a r) fun a _ => Metric.ball_mem_nhds a hr
  suffices ∃ φ : SimpleFunc E E, (∀ x, φ x ∈ K) ∧ ∀ x ∈ ⋃ a ∈ s, Metric.ball a.1 r, dist x (φ x) < r from
    this.imp fun φ h => ⟨h.1, fun x hx => h.2 x (hs hx)⟩
  clear hs
  induction s using Finset.induction with
  | empty => exact ⟨.const _ hne.some, fun _ => hne.some_mem, by simp⟩
  | insert a s _ ih =>
    obtain ⟨φ, h₁, h₂⟩ := ih
    rw [Finset.set_biUnion_insert]
    refine ⟨.piecewise (Metric.ball a.1 r) measurableSet_ball (.const _ a.1) φ, fun x => ?_, fun x hx => ?_⟩ <;>
      rw [SimpleFunc.piecewise_apply] <;> split_ifs with h
    exacts [a.2, h₁ x, h, h₂ x (hx.resolve_left h)]

theorem exists_measure_ball_le (hK : IsCompact K) (μ : Measure X) [IsFiniteMeasure μ] {ξ : X → E} (hξ : Measurable ξ)
    (h : ∀ b, μ (ξ ⁻¹' {b}) = 0) (hr : 0 < r) : ∃ δ > 0, ∀ b ∈ K, μ.real (ξ ⁻¹' Metric.ball b δ) ≤ r := by
  choose O hb hO hμ using fun b => Set.exists_isOpen_lt_of_lt (μ := μ.map ξ) {b} (.ofReal r)
    (by rw [Measure.map_apply hξ (measurableSet_singleton b), h]; positivity)
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric hK hO fun b _ => Set.mem_iUnion.2 ⟨b, hb b rfl⟩
  refine ⟨δ, hδ, fun b hb => ENNReal.toReal_le_of_le_ofReal hr.le ?_⟩
  obtain ⟨a, ha⟩ := h b hb
  exact (Measure.le_map_apply hξ.aemeasurable _).trans ((measure_mono ha).trans (hμ a).le)

end metric

theorem Sample.avg_norm_sq {Γ : Type*} (A : Sample Γ) (f : Γ → ℂ) :
    A.avg (fun y => ‖f y‖ ^ 2) = ‖A.avg fun y => f y * conj (f y)‖ := by
  rw [← Complex.norm_of_nonneg (A.le_avg (f := fun y => ‖f y‖ ^ 2) fun _ => sq_nonneg _), ← Complex.ofRealHom_eq_coe,
    A.map_avg]
  simp [Complex.mul_conj']

theorem Sample.avg_mul_le {Γ : Type*} (A : Sample Γ) {f g : Γ → ℝ} {a b c : ℝ} (hf : A.avg (f · ^ 2) ≤ a)
    (hg : A.avg (g · ^ 2) ≤ b) (hc : 0 ≤ c) (h : a * b = c ^ 2) : A.avg (fun y => f y * g y) ≤ c :=
  le_of_sq_le_sq ((Finset.expect_mul_sq_le_sq_mul_sq _ _ _).trans ((mul_le_mul hf hg (A.le_avg fun _ => sq_nonneg _)
    ((A.le_avg fun _ => sq_nonneg _).trans hf)).trans h.le)) hc

theorem Sample.avg_norm_sum_sq_le {I : Type*} (B : Sample U) (s : Finset I) (ξ : I → Dual ℚ_[p] U) {f : I → U → ℂ}
    {c : I → I → ℝ} (hf : ∀ b, ∃ k, ∀ i, f b (B.pt i) = k * character (ξ b) (B.pt i))
    (hc : ∀ b ∈ s, ∀ b' ∈ s, ‖B.avg (character (ξ b - ξ b'))‖ ≤ c b b') :
    B.avg (fun y => ‖∑ b ∈ s, f b y‖ ^ 2) ≤ B.avg fun y => ∑ b ∈ s, ∑ b' ∈ s, c b b' * (‖f b y‖ * ‖f b' y‖) := by
  choose k hk using hf
  simp only [avg_norm_sq, map_sum, Finset.sum_mul_sum, avg_sum]
  refine norm_sum_le_of_le _ fun b hb => norm_sum_le_of_le _ fun b' hb' => ?_
  have : B.avg (fun y => f b y * conj (f b' y)) = B.avg (character (ξ b - ξ b')) * (k b * conj (k b')) := by
    rw [← avg_mul_const]
    refine Finset.expect_congr rfl fun i _ => ?_
    simp only [hk, map_mul, conj_character, sub_eq_add_neg, add_character]
    ring
  exact B.le_avg fun i => this ▸ norm_mul_le_of_le (hc b hb b' hb') (by simp [hk])

@[fun_prop] theorem continuous_character_left (y : U) :
    Continuous fun ξ : U →L[ℚ_[p]] ℚ_[p] => character ξ.toLinearMap y :=
  stdChar_continuous.comp (continuous_eval_const y)

variable {ξ : X → U →L[ℚ_[p]] ℚ_[p]} {w : X → ℂ} {l : Filter (Sample U)} {M : ℝ}

variable (ξ w l) in
def IsWienerBound (κ : ℝ) : Prop := ∀ μ : Measure X, IsFiniteMeasure μ → (∀ b, μ (ξ ⁻¹' {b}) = 0) →
  ∀ᶠ A in l, A.avg (fun y => ‖∫ x, w x * character (ξ x).toLinearMap y ∂μ‖ ^ 2) ≤ κ * μ.real Set.univ ^ 2

theorem integrable_mul_character (hξ : Measurable ξ) (hw : Measurable w) (hb : Bounded w) (μ : Measure X)
    [IsFiniteMeasure μ] (y : U) : Integrable (fun x => w x * character (ξ x).toLinearMap y) μ :=
  (hb.mul ⟨1, by simp⟩).integrable (hw.mul ((continuous_character_left (p := p) y).measurable.comp hξ)) μ

variable [FiniteDimensional ℚ_[p] U]

theorem IsWienerBound.improve (hl : IsDiffuseFilter p l) (hξ : Measurable ξ) (hM : ∀ x, ‖ξ x‖ ≤ M) (hw : Measurable w)
    (hb : Bounded w) : ∃ c, 0 ≤ c ∧ c < 1 ∧ ∀ κ ≥ 0, IsWienerBound ξ w l κ → IsWienerBound ξ w l (κ * c) := by
  classical
  have := FiniteDimensional.proper ℚ_[p] (U →L[ℚ_[p]] ℚ_[p])
  obtain ⟨c₀, hc₀, gap⟩ := hl.gap (M + M)
  obtain ⟨c, hc, c1⟩ := exists_between (max_lt one_pos hc₀)
  obtain ⟨c0, hc⟩ := max_lt_iff.1 hc
  refine ⟨(1 + c) / 2, by positivity, by linarith, fun κ hκ ih μ _ hμ => ?_⟩
  obtain rfl | _ := eq_zero_or_neZero μ
  · simp
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  have hK := isCompact_closedBall (0 : U →L[ℚ_[p]] ℚ_[p]) M
  have mem (x) := mem_closedBall_zero_iff.2 (hM x)
  obtain ⟨δ, hδ, small⟩ := exists_measure_ball_le hK μ hξ hμ
    (mul_pos (half_pos (sub_pos.2 c1)) (measureReal_univ_pos (μ := μ)))
  obtain ⟨R, hR, tower⟩ := hl.tower _ (gap _ (half_pos hδ))
  obtain ⟨φ, hφ, near⟩ := exists_simpleFunc_dist_lt hK ⟨_, mem x₀⟩ (lt_min (half_pos hδ) (inv_pos.2 hR))
  have hφ := (SimpleFunc.forall_mem_range (p := (· ∈ Metric.closedBall 0 M))).2 hφ
  have near (x) := lt_min_iff.1 (near _ (mem x))
  have meas (b) : MeasurableSet (φ ∘ ξ ⁻¹' {b}) := hξ (φ.measurableSet_fiber b)
  let f (b y) := ∫ x in φ ∘ ξ ⁻¹' {b}, w x * character (ξ x).toLinearMap y ∂μ
  let m (b) := μ.real (φ ∘ ξ ⁻¹' {b})
  let k (b b' : U →L[ℚ_[p]] ℚ_[p]) := c + if dist b' b < δ / 2 then 1 else 0
  have hf (y) : ∫ x, w x * character (ξ x).toLinearMap y ∂μ = ∑ b ∈ φ.range, f b y := by
    simp only [f, ← integral_indicator (meas _)]
    rw [← integral_finsetSum _ fun b _ => (integrable_mul_character hξ hw hb μ y).indicator (meas b)]
    simp [Set.indicator_apply]
  have hm (s : Finset _) : ∑ b ∈ s, m b = μ.real (φ ∘ ξ ⁻¹' s) :=
    sum_measureReal_preimage_singleton s fun b _ => meas b
  have total : ∑ b ∈ φ.range, m b = μ.real Set.univ := by
    rw [hm]; congr 1; ext; simp
  have row (b) (hb : b ∈ φ.range) : ∑ b' ∈ φ.range, k b b' * m b' ≤ (1 + c) / 2 * μ.real Set.univ := by
    simp only [k, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, total, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter]
    suffices ∑ b' ∈ φ.range with dist b' b < δ / 2, m b' ≤ μ.real (ξ ⁻¹' Metric.ball b δ) by
      linarith [small b (hφ b hb)]
    exact (hm _).trans_le (measureReal_mono fun x hx => (dist_triangle _ (φ (ξ x)) _).trans_lt
      ((add_lt_add (near x).1 (Finset.mem_filter.1 hx).2).trans_eq (add_halves δ)))
  have h₁ := tower _ _ fun B hB hd => B.avg_norm_sum_sq_le φ.range (·.toLinearMap) (f := f) (c := k)
    (fun b => by
      obtain ⟨j⟩ := B.nonempty
      refine ⟨f b (B.pt j) * character b.toLinearMap (-B.pt j), fun i => ?_⟩
      simp only [f, ← integral_mul_const]
      refine setIntegral_congr_fun (meas b) ?_
      rintro x (rfl : φ (ξ x) = b)
      simp only [character, mul_assoc, ← AddChar.map_add_eq_mul]
      refine congrArg _ (stdChar_eq_of_norm_sub_le (le_of_eq_of_le ?_ (((ξ x - φ (ξ x)).le_of_opNorm_le_of_le
        ((dist_eq_norm _ _).ge.trans (near x).2.le) (hd i j)).trans inv_mul_le_one)))
      congr 1; simp; ring)
    fun b hb b' hb' => by
      simp only [k]
      split_ifs with h
      · exact B.norm_avg_le fun _ => by simpa using c0.le
      · exact (hB (b - b') (by rwa [← dist_eq_norm', ← not_lt]) (norm_sub_le_of_le
          (mem_closedBall_zero_iff.1 (hφ b hb)) (mem_closedBall_zero_iff.1 (hφ b' hb')))).trans (by linarith)
  have h₂ := φ.range.eventually_all.2 fun b _ => ih (μ.restrict (φ ∘ ξ ⁻¹' {b})) inferInstance
    fun a => Measure.absolutelyContinuous_restrict (hμ a)
  filter_upwards [h₁, h₂] with A h₁ h₂
  simp only [measureReal_restrict_apply_univ] at h₂
  simp only [Sample.avg_sum, Sample.avg_const_mul, ← hf] at h₁
  calc _ ≤ _ := h₁
    _ ≤ ∑ b ∈ φ.range, ∑ b' ∈ φ.range, k b b' * (κ * m b * m b') := by
      refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun b' hb' => mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact A.avg_mul_le (h₂ b hb) (h₂ b' hb') (by positivity) (by ring)
    _ ≤ ∑ b ∈ φ.range, κ * m b * ((1 + c) / 2 * μ.real Set.univ) := Finset.sum_le_sum fun b hb => by
      simp only [mul_left_comm (k _ _), ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (row b hb) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, total]; ring

theorem negligible_integral_character (hξ : Measurable ξ) (hM : ∀ x, ‖ξ x‖ ≤ M) (hw : Measurable w) (hb : Bounded w)
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ b, μ (ξ ⁻¹' {b}) = 0) :
    Negligible p fun y => ∫ x, w x * character (ξ x).toLinearMap y ∂μ := fun l hl ε hε => by
  obtain ⟨c, c0, c1, h⟩ := IsWienerBound.improve hl hξ hM hw hb
  have key (n : ℕ) : IsWienerBound ξ w l (supNorm w ^ 2 * c ^ n) := by
    induction n with
    | zero =>
      refine fun ν _ _ => .of_forall fun A => A.avg_le fun i => ?_
      rw [pow_zero, mul_one, ← mul_pow]
      gcongr
      exact norm_integral_le_of_norm_le_const (.of_forall fun x => by simpa using hb.le_supNorm x)
    | succ n ih => rw [pow_succ c, ← mul_assoc]; exact h _ (by positivity) ih
  obtain ⟨n, hn⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one c0 c1).const_mul (supNorm w ^ 2)).mul_const
    (μ.real Set.univ ^ 2)).eventually_le_const (u := ε ^ 2) (by simpa using pow_pos hε 2)).exists
  filter_upwards [key n μ inferInstance hμ] with A hA
  simpa using A.avg_mul_le (g := fun _ => 1) (hA.trans hn) (by simp) hε.le (mul_one _)

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
