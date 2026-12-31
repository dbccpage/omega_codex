import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Kernels
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Splitting

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

section general
variable {Γ X I 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {C : ℝ}

theorem tendsto_avg_integral {l : Filter I} [l.IsCountablyGenerated] (A : I → Sample Γ) (G : I → X → Γ → 𝕜)
    (hm : ∀ i y, Measurable (G i · y)) (hC : ∀ i x y, ‖G i x y‖ ≤ C)
    (h : ∀ᵐ x ∂μ, Tendsto (fun i => (A i).avg (G i x)) l (𝓝 0)) :
    Tendsto (fun i => (A i).avg fun y => ∫ x, G i x y ∂μ) l (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (.of_forall fun i => ((A i).measurable_avg (hm i)).aestronglyMeasurable)
    (.of_forall fun i => .of_forall fun x => (A i).norm_avg_le fun _ => hC i x _) (integrable_const _) h
  rw [integral_zero] at this
  exact this.congr fun i => (Sample.avg_integral _ fun y => Bounded.integrable ⟨C, (hC i · y)⟩ (hm i y) μ).symm

theorem norm_mul_conj_le {a b : ℂ} {D : ℝ} (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ D) : ‖a * conj b‖ ≤ C * D :=
  norm_mul_le_of_le ha (by rwa [RCLike.norm_conj])

theorem Sample.avg_norm_integral_le (B : Sample Γ) {G : X → Γ → ℂ} (hm : ∀ y, Measurable (G · y))
    (hC : ∀ x y, ‖G x y‖ ≤ C) {t : ℝ} (ht : 0 ≤ t) : 2 * t * B.avg (fun y => ‖∫ x, G x y ∂μ‖) ≤
      μ.real Set.univ * t ^ 2 + B.avg fun b => B.avg fun a => ‖∫ x, G x a * conj (G x b) ∂μ‖ := by
  choose u hu hF using fun y => Complex.exists_norm_eq_mul_self (∫ x, G x y ∂μ)
  let Z (x) := B.avg fun y => u y * G x y
  have hi (y) := (Bounded.integrable ⟨C, (hC · y)⟩ (hm y) μ).const_mul (u y)
  have hi₂ (b a) := (Bounded.integrable ⟨_, fun x => norm_mul_conj_le (hC x a) (hC x b)⟩
    ((hm a).mul (Complex.continuous_conj.measurable.comp (hm b))) μ).const_mul (u a * conj (u b))
  have sq (x) : ((‖Z x‖ ^ 2 : ℝ) : ℂ) = B.avg fun b => B.avg fun a => u a * conj (u b) * (G x a * conj (G x b)) := by
    simp only [mul_mul_mul_comm (u _), ← map_mul, avg_mul_const, avg_const_mul, ← map_avg, Complex.mul_conj',
      Complex.ofReal_pow, Z]
  have hZ : Integrable (fun x => ‖Z x‖ ^ 2) μ := by
    simpa [← sq] using (B.integrable_avg fun b => B.integrable_avg (hi₂ b)).norm
  have h₁ : B.avg (fun y => ‖∫ x, G x y ∂μ‖) ≤ ∫ x, ‖Z x‖ ∂μ := by
    refine (Real.le_norm_self _).trans (le_of_eq_of_le ?_ (norm_integral_le_integral_norm _))
    rw [← B.avg_integral hi, ← Complex.norm_real, ← Complex.ofRealHom_eq_coe, B.map_avg]
    simp only [integral_const_mul, Complex.ofRealHom_eq_coe, hF]
  have h₂ : ∫ x, ‖Z x‖ ^ 2 ∂μ ≤ B.avg fun b => B.avg fun a => ‖∫ x, G x a * conj (G x b) ∂μ‖ := by
    refine (Real.le_norm_self _).trans ?_
    rw [← Complex.norm_real, ← integral_complex_ofReal, funext sq, ← B.avg_integral fun b => B.integrable_avg (hi₂ b)]
    refine (B.norm_avg _).trans (B.avg_mono fun j => ?_)
    rw [← B.avg_integral (hi₂ _)]
    exact (B.norm_avg _).trans (by simp [integral_const_mul, hu])
  have h₃ : ∫ x, 2 * t * ‖Z x‖ ∂μ ≤ ∫ x, t ^ 2 + ‖Z x‖ ^ 2 ∂μ :=
    integral_mono ((B.integrable_avg hi).norm.const_mul _) ((integrable_const _).add hZ) fun x => two_mul_le_add_sq _ _
  rw [integral_const_mul, integral_add (integrable_const _) hZ, integral_const, smul_eq_mul] at h₃
  nlinarith

end general

variable {p : ℕ} [Fact p.Prime] {U X : Type*} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [FiniteDimensional ℚ_[p] U]
  {ω : Curvature p U} {Λ : Submodule ℚ (Dual ℚ_[p] U)} {G : X → U → ℂ} {l : Filter (Sample U)}

theorem IsDiffuseFilter.tendsto_diff (hl : IsDiffuseFilter p l) {f : U → ℂ} (hb : Bounded f) {ξ : Dual ℚ_[p] U}
    (hξ : ξ ≠ 0) (h : ∀ ε > 0, ∃ C, ∀ a, C < ‖ξ a‖ → ‖f a‖ ≤ ε) :
    Tendsto (fun A => A.diff.avg fun a => ‖f a‖) l (𝓝 0) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
  obtain ⟨M, hM, hb⟩ := hb.exists_pos
  obtain ⟨C, hC⟩ := h _ (half_pos hε)
  filter_upwards [hl.sparseNearHyperplane (LinearMap.toContinuousLinearMap ξ) (by simpa) C _ (div_pos (half_pos hε) hM)] with A hA
  refine mem_closedBall_zero_iff.2 ((A.diff.norm_avg _).trans
    ((A.diff.avg_mono (g := fun a => M * (if ‖ξ a‖ ≤ C then 1 else 0) + ε / 2) fun i => ?_).trans ?_))
  · rw [norm_norm]
    split_ifs with h
    exacts [by linarith [hb (A.diff.pt i)], by linarith [hC _ (not_le.1 h)]]
  · rw [Sample.avg_add, Sample.avg_const_mul, Sample.avg_const]
    exact (add_le_add ((le_div_iff₀' hM).1 hA) le_rfl).trans (add_halves ε).le

namespace IsNilFamily
variable (hG : IsNilFamily p G)
include hG

theorem exists_finset (R : ℝ) : ∃ s : Finset U, ∀ a, ‖a‖ ≤ R → ∃ d ∈ s, ∀ x y, G x (y + a) = G x (y + d) := by
  have := FiniteDimensional.proper ℚ_[p] U
  obtain ⟨s, -, hs⟩ := (isCompact_closedBall (0 : U) R).elim_nhds_subcover
    (fun d => {a | ∀ x, Function.Periodic (G x) (a - d)}) fun d _ => tendsto_sub_nhds_zero_iff.2 tendsto_id hG.periodic
  refine ⟨s, fun a ha => ?_⟩
  obtain ⟨d, hd, h⟩ := Set.mem_iUnion₂.1 (hs (mem_closedBall_zero_iff.2 ha))
  exact ⟨d, hd, fun x y => by simpa using h x (y + d)⟩

theorem exists_countable : ∃ s : Set U, s.Countable ∧ ∀ a, ∃ d : s, ∀ x y, G x (y + a) = G x (y + d) := by
  choose s hs using fun n : ℕ => hG.exists_finset n
  refine ⟨⋃ n, s n, Set.countable_iUnion fun n => (s n).countable_toSet, fun a => ?_⟩
  obtain ⟨d, hd, h⟩ := hs _ a (Nat.le_ceil _)
  exact ⟨⟨d, Set.mem_iUnion.2 ⟨_, hd⟩⟩, h⟩

variable [MeasurableSpace X] (hm : ∀ y, Measurable (G · y)) (μ : Measure X) [IsFiniteMeasure μ]
include hm

theorem isBorel : IsBorel G := fun t ht => by
  obtain ⟨s, hs, h⟩ := hG.exists_countable
  have := hs.to_subtype
  choose d hd using h
  rw [show G = (fun (v : s → ℂ) a => v (d a)) ∘ fun x a => G x a by ext x a; simpa using hd a x 0, Set.preimage_comp]
  exact measurable_pi_iff.2 (fun a => hm _) (ht.preimage (by fun_prop)).measurableSet

omit [FiniteDimensional ℚ_[p] U] in
theorem integrable (y : U) : Integrable (G · y) μ := Bounded.integrable (hG.bounded.imp fun _ h x => h x y) (hm y) μ

theorem measurableSet (ω : Curvature p U) : MeasurableSet {x | IsNilsequence ω (G x)} :=
  (hG.isBorel hm).measurableSet (fun x => (hG.nil x).choose_spec.isNil) ω

theorem exists_correlation (h : ∀ ω : Curvature p U, ∀ᵐ x ∂μ, IsNilsequence ω (G x) → G x = 0)
    (hl : IsDiffuseFilter p l) {ε : ℝ} (hε : 0 < ε) :
    letI H (a y : U) := ∫ x, G x (y + a) * conj (G x y) ∂μ
    (∀ a, Negligible p fun y => H a y - nilPart p (H a) y) ∧
      ∃ r : U → ℝ, (∀ a y, ‖nilPart p (H a) y‖ ≤ r a + ε) ∧ Tendsto (fun A => A.diff.avg r) l (𝓝 0) := by
  have := FiniteDimensional.proper ℚ_[p] U
  have := hl.countable
  let H (a y : U) := ∫ x, G x (y + a) * conj (G x y) ∂μ
  obtain ⟨C, hC⟩ := hG.bounded
  choose ω hω using hG.nil
  have nil (a x) := ((hω x).translate a).mul_star (hω x)
  have bound (a x y) := norm_mul_conj_le (hC x (y + a)) (hC x y)
  have borel (a : U) := (hG.isBorel hm).map (fun F y => F (y + a) * conj (F y)) (by fun_prop)
  have hP (a) : IsNilsequence (0 : Curvature p U) (nilPart p (H a)) ∧
      Negligible p fun y => H a y - nilPart p (H a) y := by
    obtain ⟨P, hP⟩ := (borel a).splits_zero (μ := μ) (bound a) (.of_forall (nil a))
    rwa [hP.1.isNil.nilPart_eq (F := H a) hP.2.tendsto]
  obtain ⟨Λ, hΛ, base⟩ : ∃ Λ : Submodule ℚ (Dual ℚ_[p] U), (Λ : Set (Dual ℚ_[p] U)).Countable ∧
      ∀ a, HasBase Λ 0 (nilPart p (H a)) := by
    obtain ⟨s, hs, h⟩ := hG.exists_countable
    choose Λ hΛ base using fun a => (hP a).1.exists_countable_base
    refine ⟨_, countable_span (hs.biUnion fun a _ => hΛ a), fun a => ?_⟩
    obtain ⟨d, hd⟩ := h a
    simp only [H, hd]
    exact (base d).mono fun ξ hξ => Submodule.subset_span (Set.mem_biUnion d.2 hξ)
  choose K hK peak using fun a => (hP a).1.exists_kernel (base a) hε
  let c (a x) := mean fun y => K a y * (G x (y + a) * conj (G x y))
  have hc (a x) : HasMean _ (c a x) := ((hK a).nil.mul (nil a x)).isNil.isAlmostNil.hasMean
  have cle (a x) : ‖c a x‖ ≤ C * C * 1 := (hc a x).norm_le ((hK a).hasMean.const_mul _) fun y =>
    (norm_mul_le_of_le le_rfl (bound a x y)).trans_eq (mul_comm _ _)
  have int (a) := hasMean_integral μ (fun y => ((borel a).measurable y).const_mul (K a y))
    ⟨_, fun x y => norm_mul_le_of_le ((hK a).nil.bounded.le_supNorm y) (bound a x y)⟩
    (fun x => ((hK a).nil.mul (nil a x)).uniformContinuous) (hc a)
  refine ⟨fun a => (hP a).2, fun a => ∫ x, ‖c a x‖ ∂μ, fun a y => ?_, tendsto_avg_integral _ (fun _ x a => ‖c a x‖)
    (fun _ a => (int a).1.norm) (fun _ x a => (norm_norm _).trans_le (cle a x)) ?_⟩
  · have hb : Bounded (H a) := ⟨_, fun y => norm_integral_le_of_norm_le_const (.of_forall (bound a · y))⟩
    have := (int a).2.sub (((hK a).nil.bounded.mul (hb.sub (hP a).1.bounded)).hasMean_zero
      ((hK a).nil.bounded.mul_tendsto (hP a).2.tendsto))
    refine ((hP a).1.bounded.le_supNorm y).trans ((peak a).trans (add_le_add ?_ le_rfl))
    rw [(this.congr (g := fun y => K a y * nilPart p (H a) y) (fun y => by rw [integral_const_mul]; ring)
      (sub_zero _)).mean_eq]
    exact norm_integral_le_integral_norm _
  · filter_upwards [(ae_ball_iff (countable_support_le hΛ)).2 fun ω _ => h ω] with x hx
    by_cases h0 : G x = 0
    · simp [c, h0, (hasMean_const (Γ := U) (0 : ℂ)).mean_eq, tendsto_const_nhds]
    obtain ⟨ξ, hξ, decay⟩ := (hω x).exists_decay (Λ := Λ) h0 fun hs => h0 (hx _ ⟨(hω x).isotropic h0, hs⟩ (hω x))
    exact hl.tendsto_diff ⟨_, (cle · x)⟩ hξ fun δ hδ => (decay δ hδ).imp fun _ h a ha => h a ha _ (hK a)

theorem negligible (h : ∀ ω : Curvature p U, ∀ᵐ x ∂μ, IsNilsequence ω (G x) → G x = 0) :
    Negligible p fun y => ∫ x, G x y ∂μ := fun l hl ε hε => by
  obtain ⟨C, hC⟩ := hG.bounded
  obtain ⟨t, ht, htε⟩ := exists_pos_mul_lt hε (μ.real Set.univ + 3)
  have t2 := pow_pos ht 2
  obtain ⟨neg, r, hr, lim⟩ := hG.exists_correlation hm μ h hl t2
  obtain ⟨R, -, tower⟩ := hl.tower _ (lim.eventually_le_const t2)
  obtain ⟨s, hs⟩ := hG.exists_finset R
  let H (a y : U) := ∫ x, G x (y + a) * conj (G x y) ∂μ
  let n (y) := ∑ d ∈ s, ‖H d y - nilPart p (H d) y‖
  have key (a b) (hab : ‖a - b‖ ≤ R) : ‖∫ x, G x a * conj (G x b) ∂μ‖ ≤ r (a - b) + t ^ 2 + n b := by
    obtain ⟨d, hd, h⟩ := hs _ hab
    have : ‖H d b - nilPart p (H d) b‖ ≤ n b :=
      Finset.single_le_sum (f := fun d => ‖H d b - nilPart p (H d) b‖) (fun _ _ => norm_nonneg _) hd
    simpa [H, ← h] using norm_add_le_of_le (hr (a - b) b) this
  have h₁ := tower (fun y => 2 * t * ‖∫ x, G x y ∂μ‖) (fun y => (μ.real Set.univ + 2) * t ^ 2 + n y)
    fun B (hB : B.diff.avg r ≤ t ^ 2) hd => by
      have : (B.avg fun b => B.avg fun a => ‖∫ x, G x a * conj (G x b) ∂μ‖) ≤
          B.avg fun b => B.avg fun a => r (a - b) + t ^ 2 + n b :=
        B.avg_mono fun j => B.avg_mono fun i => key _ _ (hd i j)
      simp only [Sample.avg_add, Sample.avg_const, Sample.avg_const_mul, Sample.avg_diff] at this hB ⊢
      linarith [B.avg_norm_integral_le (μ := μ) hm hC ht.le]
  obtain ⟨δ, hδ, hδt⟩ := exists_pos_mul_lt t2 s.card
  filter_upwards [h₁, s.eventually_all.2 fun d _ => neg d l hl δ hδ] with A h₁ h₂
  have : A.avg n ≤ s.card • δ := (A.avg_sum _ _).trans_le (Finset.sum_le_card_nsmul _ _ _ h₂)
  rw [nsmul_eq_mul] at this
  rw [Sample.avg_add, Sample.avg_const, Sample.avg_const_mul] at h₁
  exact le_of_mul_le_mul_left (by nlinarith) (mul_pos two_pos ht)

end IsNilFamily

variable (G) in
def fibre (ω : Curvature p U) : Set X := {x | IsNilsequence ω (G x) ∧ G x ≠ 0}

omit [FiniteDimensional ℚ_[p] U] in
theorem disjoint_fibre : Pairwise (Function.onFun Disjoint (fibre (p := p) G)) :=
  fun _ _ h => Set.disjoint_left.2 fun _ h₁ h₂ => h (h₁.1.unique h₂.1 h₁.2)

namespace IsNilFamily
variable [MeasurableSpace X] (hG : IsNilFamily p G) (hm : ∀ y, Measurable (G · y)) (μ : Measure X) [IsFiniteMeasure μ]
include hG hm

theorem measurableSet_fibre (ω : Curvature p U) : MeasurableSet (fibre G ω) :=
  (hG.measurableSet hm ω).diff (hG.isBorel hm {0} isClosed_singleton)

theorem splits : Splits p (IsNil p) fun y => ∫ x, G x y ∂μ := by
  obtain ⟨C, hC⟩ := hG.bounded
  have meas := hG.measurableSet_fibre hm
  let D := {ω : Curvature p U | 0 < μ (fibre G ω)}
  have : Countable D := (Measure.countable_meas_pos_of_disjoint_iUnion meas disjoint_fibre).to_subtype
  have disj : Pairwise (Function.onFun Disjoint fun ω : D => fibre G ω.1) :=
    disjoint_fibre.comp_of_injective Subtype.val_injective
  have all := MeasurableSet.iUnion fun ω : D => meas ω
  simp only [← integral_add_compl all (hG.integrable hm μ _),
    integral_iUnion (fun ω : D => meas ω) disj (hG.integrable hm μ _).integrableOn]
  refine .add ((IsUniformLimit.splits (fun ε hε => ?_) fun _ => id).mono fun _ h => h.isNil)
    (hG.negligible hm _ fun ω => (ae_restrict_iff' all.compl).2 ?_).splits
  · have sum : Summable fun ω : D => μ.real (fibre G ω.1) := summable_of_sum_le (fun _ => measureReal_nonneg)
      fun _ => sum_measureReal_le_measureReal_univ (fun ω _ => meas _) (disj.set_pairwise _)
    obtain ⟨s, hs⟩ := (Metric.tendstoUniformly_iff.1 (tendstoUniformly_tsum (sum.mul_left C) fun (ω : D) y =>
      norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (fibre G ω.1)) fun x _ => hC x y) ε hε).exists
    refine ⟨_, .sum fun ω _ => ?_, fun y => (dist_eq_norm _ _).ge.trans (hs y).le⟩
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (ne_of_gt ω.2)
    exact (hG.isBorel hm).splits hC (ae_restrict_of_forall_mem (meas ω) fun _ => And.left) hx.1 hx.2
  · by_cases h : ω ∈ D
    · exact .of_forall fun x hx h₁ => by_contra fun h₂ => hx (Set.mem_iUnion.2 ⟨⟨ω, h⟩, h₁, h₂⟩)
    · exact (measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (not_lt.1 h))).mono
        fun x hx _ h₁ => by_contra fun h₂ => hx ⟨h₁, h₂⟩

theorem isAlmostNil : IsAlmostNil p fun y => ∫ x, G x y ∂μ :=
  let ⟨_, hC⟩ := hG.bounded
  ⟨⟨_, fun y => norm_integral_le_of_norm_le_const (.of_forall (hC · y))⟩,
    (hG.splits hm μ).imp fun _ => .imp_right Negligible.tendsto⟩

theorem tendsto_avg_mul_conj [TopologicalSpace.SeparableSpace U] {K : U → ℂ} (hK : IsNilsequence ω K)
    (h : ∀ᵐ x ∂μ, IsNilsequence ω (G x) → G x = 0) (y : ℕ → U) {w : ℕ → X → ℂ} (hw : ∀ n, Measurable (w n))
    (hb : ∃ C, ∀ n x, ‖w n x‖ ≤ C) :
    Tendsto (fun n => (folner U n).avg fun a => (∫ x, w n x * G x (y n + a) ∂μ) * conj (K (y n + a))) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hG.bounded
  obtain ⟨D, hD⟩ := hb
  simp only [← integral_mul_const]
  refine tendsto_avg_integral _ (fun n x a => w n x * G x (y n + a) * conj (K (y n + a)))
    (fun n a => ((hw n).mul (hm _)).mul_const _)
    (fun n x a => norm_mul_conj_le (norm_mul_le_of_le (hD n x) (hC x _)) (hK.bounded.le_supNorm _)) (h.mono fun x hx => ?_)
  obtain ⟨η, hη⟩ := hG.nil x
  obtain rfl | hne := eq_or_ne η ω
  · simp [hx hη]
  simp only [mul_assoc, Sample.avg_const_mul]
  have nil := hη.mul hK.star
  exact Bounded.mul_tendsto ⟨D, (hD · x)⟩
    ((hasMean_iff_folner nil.uniformContinuous).1 (nil.hasMean_zero (mt add_neg_eq_zero.1 hne)) y)

theorem tendsto_avg_sq [TopologicalSpace.SeparableSpace U]
    (h : ∀ ω : Curvature p U, ∀ᵐ x ∂μ, IsNilsequence ω (G x) → G x = 0) (y : ℕ → U) {w : ℕ → X → ℂ}
    (hw : ∀ n, Measurable (w n)) (hb : ∃ C, ∀ n x, ‖w n x‖ ≤ C) :
    Tendsto (fun n => (folner U n).avg fun a => ‖∫ x, w n x * G x (y n + a) ∂μ‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hG.bounded
  obtain ⟨D, hD⟩ := id hb
  have bound (n a x) := norm_mul_le_of_le (hD n x) (hC x a)
  simp only [Sample.avg_norm_sq, ← tendsto_zero_iff_norm_tendsto_zero, ← integral_mul_const]
  refine tendsto_avg_integral _ (fun n x a => w n x * G x (y n + a) * conj (∫ x, w n x * G x (y n + a) ∂μ))
    (fun n a => ((hw n).mul (hm _)).mul_const _)
    (fun n x a => norm_mul_conj_le (bound n _ x) (norm_integral_le_of_norm_le_const (.of_forall (bound n _))))
    (.of_forall fun x => ?_)
  obtain ⟨ω, hω⟩ := hG.nil x
  simp only [mul_assoc, Sample.avg_const_mul]
  refine Bounded.mul_tendsto ⟨D, (hD · x)⟩ ?_
  simpa [Sample.map_avg, mul_comm (G x _)] using (hG.tendsto_avg_mul_conj hm μ hω (h ω) y hw hb).star

theorem component_eq {s : Set X} (hs : MeasurableSet s) (h : fibre G ω ⊆ s) :
    component ω (fun y => ∫ x, G x y ∂μ) = component ω fun y => ∫ x in s, G x y ∂μ := by
  have := FiniteDimensional.proper ℚ_[p] U
  have hc := (hG.isAlmostNil hm (μ.restrict s)).isComponent ω
  refine IsComponent.eq ⟨hc.1, fun K hK => ?_⟩
  have : HasMean (fun y => (∫ x in sᶜ, 1 * G x y ∂μ) * conj (K y)) 0 := hasMean_of_tendsto (folner U) fun y =>
    hG.tendsto_avg_mul_conj hm _ hK (ae_restrict_of_forall_mem hs.compl fun x hx h₁ => by_contra fun h₂ => hx (h ⟨h₁, h₂⟩))
      y (w := fun _ _ => 1) (fun _ => measurable_const) ⟨_, fun _ _ => le_rfl⟩
  refine ((hc.2 K hK).add this).congr (fun y => ?_) (add_zero 0)
  simp only [one_mul, setIntegral_compl hs (hG.integrable hm μ y)]
  ring

theorem sum_supNorm_le {C : ℝ} (hC : ∀ x y, ‖G x y‖ ≤ C) (s : Finset (Curvature p U)) :
    ∑ ω ∈ s, supNorm (component ω fun y => ∫ x, G x y ∂μ) ≤ C * μ.real Set.univ := by
  have meas := hG.measurableSet_fibre hm
  refine (Finset.sum_le_sum (g := fun ω => C * μ.real (fibre G ω)) fun ω _ => ?_).trans ?_
  · rw [hG.component_eq hm μ (meas ω) le_rfl]
    exact supNorm_le (norm_component_le
      (fun y => norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) fun x _ => hC x y) ω)
  obtain _ | ⟨⟨x⟩⟩ := isEmpty_or_nonempty X
  · simp [μ.eq_zero_of_isEmpty]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_measureReal_le_measureReal_univ (fun ω _ => meas ω)
    (disjoint_fibre.set_pairwise _)) ((norm_nonneg _).trans (hC x 0))

theorem component_integral (hΛ : (Λ : Set (Dual ℚ_[p] U)).Countable)
    (h : ∀ x, IsNilsequence ω (G x) → HasBase Λ ω (G x)) :
    component ω (fun y => ∫ x, G x y ∂μ) = fun y => ∫ x in {x | IsNilsequence ω (G x)}, G x y ∂μ :=
  (hG.component_eq hm μ (hG.measurableSet hm ω) fun _ => And.left).trans
    (isNilsequence_integral hΛ (hG.integrable hm _) hG.bounded.choose_spec
      (ae_restrict_of_forall_mem (hG.measurableSet hm ω) fun x hx => ⟨hx, h x hx⟩)).component_self

theorem hasBase_component (hΛ : (Λ : Set (Dual ℚ_[p] U)).Countable)
    (h : ∀ x, IsNilsequence ω (G x) → HasBase Λ ω (G x)) :
    HasBase Λ ω (component ω fun y => ∫ x, G x y ∂μ) := by
  rw [hG.component_integral hm μ hΛ h]
  exact hasBase_integral hΛ (hG.integrable hm _) hG.bounded.choose_spec
    (ae_restrict_of_forall_mem (hG.measurableSet hm ω) h)

end IsNilFamily

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
