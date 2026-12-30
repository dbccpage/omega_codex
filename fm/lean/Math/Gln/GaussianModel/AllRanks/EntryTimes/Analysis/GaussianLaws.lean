import Gln.GaussianModel.AllRanks.Chain.SmoothedBall
import Gln.GaussianModel.AllRanks.Chart.ReductionTheory.QuadraticForms

noncomputable section

namespace Grand.Entry

open MeasureTheory ProbabilityTheory Matrix Real BallForms
open scoped RealInnerProductSpace

variable {n k : ℕ} {q : Matrix (Fin n) (Fin n) ℝ} {f : Euc (Fin n) → ℝ} {K s : ℝ}

theorem inner_eq_dot (u v : Euc (Fin n)) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := dotProduct_comm v.ofLp u.ofLp

theorem norm_sq_eq_dot (u : Euc (Fin n)) : ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by rw [← real_inner_self_eq_norm_sq, inner_eq_dot]

theorem integrable_of_abs_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) (h : ∀ v, |f v| ≤ K) : Integrable f μ := .of_bound hf.aestronglyMeasurable K (.of_forall h)

theorem integral_gram (B : Matrix (Fin n) (Fin n) ℝ) (hf : Continuous f) : ∫ v, f v ∂gauss (Bᵀ * B) = ∫ x, f (toEuclideanLin Bᵀ x) ∂gauss 1 := by
  rw [← integral_map (toEuclideanLin Bᵀ).continuous_of_finiteDimensional.aemeasurable hf.aestronglyMeasurable, map_gauss .one]
  simp

theorem integral_gauss_one (f : Euc (Fin n) → ℝ) : ∫ x, f x ∂gauss 1 = ∫ x, exp (-π * ‖x‖ ^ 2) * f x := by
  rw [gauss_one, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [exp_nonneg]

theorem integral_gauss_smul (h : q.PosSemidef) (hf : Continuous f) (s : ℝ) : ∫ v, f v ∂gauss (s ^ 2 • q) = ∫ v, f (s • v) ∂gauss q := by
  rw [← map_smul_gauss h, integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem integrable_bell (hs : 0 < s) : Integrable fun x : Euc (Fin n) => exp (-s * ‖x‖ ^ 2) :=
  .of_integral_ne_zero (by rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hs]; positivity)

theorem integral_gauss_add (h : q.PosSemidef) (hf : Continuous f) (ξ : Fin n → ℝ) :
    ∫ v, f (v + .toLp 2 (q *ᵥ ξ)) ∂gauss q = ∫ v, exp (2 * π * (ξ ⬝ᵥ v) - π * (ξ ⬝ᵥ q *ᵥ ξ)) * f v ∂gauss q := by
  obtain ⟨B, rfl⟩ := Tube.exists_gram h
  rw [integral_gram B (by fun_prop), integral_gram B (by fun_prop), integral_gauss_one, integral_gauss_one,
    ← integral_sub_right_eq_self _ (.toLp 2 (B *ᵥ ξ))]
  congr 1 with x
  rw [← mul_assoc, ← exp_add]
  congr 2
  · simp only [norm_sq_eq_dot, WithLp.ofLp_sub, toLpLin_apply, ← mulVec_mulVec, dotProduct_mulVec ξ Bᵀ, vecMul_transpose, dotProduct_sub,
      sub_dotProduct, dotProduct_comm x.ofLp (B *ᵥ ξ)]
    ring
  · simp [toLpLin_apply, mulVec_sub]

theorem gauss_parallelogram (h : q.PosSemidef) (hf : Continuous f) (hc : HasCompactSupport f) (pos : ∀ v, 0 ≤ f v) (ξ : Fin n → ℝ) :
    2 * exp (-π * (ξ ⬝ᵥ q *ᵥ ξ)) * ∫ v, f v ∂gauss q ≤ (∫ v, f (v + .toLp 2 (q *ᵥ ξ)) ∂gauss q) + ∫ v, f (v + .toLp 2 (q *ᵥ -ξ)) ∂gauss q := by
  have i (ξ : Fin n → ℝ) : Integrable (fun v : Euc (Fin n) => exp (2 * π * (ξ ⬝ᵥ v) - π * (ξ ⬝ᵥ q *ᵥ ξ)) * f v) (gauss q) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hc.mul_left
  rw [integral_gauss_add h hf, integral_gauss_add h hf, ← integral_add (i _) (i _), ← integral_const_mul]
  refine integral_mono ((hf.integrable_of_hasCompactSupport hc).const_mul _) ((i _).add (i _)) fun v => ?_
  simp only [← add_mul, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, sub_eq_add_neg, exp_add, neg_mul, mul_neg]
  gcongr ?_ * _ * _
  · exact pos v
  · linarith [add_one_le_exp (2 * π * (ξ ⬝ᵥ v)), add_one_le_exp (-(2 * π * (ξ ⬝ᵥ v)))]

theorem exists_integral_bell (h : q.PosSemidef) (x : Euc (Fin n)) : ∃ P ≥ 0, ∀ s : ℝ,
    ∫ v, exp (-π * ‖s • x + v‖ ^ 2) ∂gauss q = exp (-(P * s ^ 2)) * ∫ v, exp (-π * ‖v‖ ^ 2) ∂gauss q := by
  obtain ⟨ξ, e⟩ := mulVec_surjective_iff_isUnit.2 (PosDef.one.add_posSemidef h).isUnit x.ofLp
  refine ⟨π * (ξ ⬝ᵥ ξ + ξ ⬝ᵥ q *ᵥ ξ), mul_nonneg pi_pos.le (add_nonneg (Tube.dot_nonneg ξ) (Tube.quad_nonneg h ξ)), fun s => ?_⟩
  rw [← integral_const_mul]
  refine Eq.trans ?_ ((integral_gauss_add h (f := fun v => exp (-π * ‖.toLp 2 (s • ξ) + v‖ ^ 2)) (by fun_prop) (s • ξ)).trans ?_) <;> congr 1 with v
  · congr 4
    ext i
    simp [← e, add_mulVec, mulVec_smul]
    ring
  · simp only [← exp_add, norm_sq_eq_dot, WithLp.ofLp_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      dotProduct_comm v.ofLp ξ, smul_eq_mul]
    ring_nf

theorem integral_gauss_le (h : q.PosSemidef) (hf : Continuous f) (pos : ∀ v, 0 ≤ f v) (le : ∀ v, f v ≤ K) (hs : 1 ≤ s) :
    ∫ v, f v ∂gauss q ≤ s ^ n * ∫ v, f (s • v) ∂gauss q := by
  obtain ⟨B, rfl⟩ := Tube.exists_gram h
  have cB := (toEuclideanLin Bᵀ).continuous_of_finiteDimensional
  rw [integral_gram B hf, integral_gram B (by fun_prop), integral_gauss_one, integral_gauss_one, ← inv_mul_le_iff₀ (by positivity)]
  have := Measure.integral_comp_smul_of_nonneg volume (fun x : Euc (Fin n) => exp (-π * ‖x‖ ^ 2) * f (toEuclideanLin Bᵀ x)) s (hR := by linarith)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at this
  rw [← this]
  refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (exp_nonneg _) (pos _))
    ((integrable_bell pi_pos).mul_bdd (c := K) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun x => (abs_of_nonneg (pos _)).trans_le (le _))) (.of_forall fun x => ?_)
  simp only [map_smul, neg_mul, norm_smul]
  gcongr exp (-(π * ?_ ^ 2)) * _
  · exact pos _
  · exact le_mul_of_one_le_left (norm_nonneg _) (hs.trans (le_abs_self s))

theorem integrable_norm_pow (q : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Integrable (fun v => ‖v‖ ^ k) (gauss q) :=
  (IsGaussian.memLp_id (gauss q) k (by simp)).integrable_norm_pow'

variable (n k) in
theorem exists_moment : ∃ C > 0, ∀ {q : Matrix (Fin n) (Fin n) ℝ}, q.PosSemidef → ∫ v, ‖v‖ ^ k ∂gauss q ≤ C * √q.trace ^ k := by
  refine ⟨(∫ v : Euc (Fin n), ‖v‖ ^ k ∂gauss 1) + 1, by positivity, fun {q} h => ?_⟩
  obtain ⟨B, rfl⟩ := Tube.exists_gram h
  rw [integral_gram B (by fun_prop), add_mul, ← integral_mul_const]
  refine le_add_of_le_of_nonneg (integral_mono_of_nonneg (.of_forall fun _ => by positivity) ((integrable_norm_pow 1 k).mul_const _)
    (.of_forall fun x => ?_)) (by positivity)
  dsimp only
  rw [← mul_pow]
  gcongr
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← sqrt_mul (by positivity), trace, Finset.mul_sum]
  refine sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  simpa [toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply, ← sq, mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq .univ x.ofLp (B · i)

variable (n k) in
theorem exists_abs_integral_le : ∃ C > 0, ∀ {q : Matrix (Fin n) (Fin n) ℝ} {f : Euc (Fin n) → ℝ} {K : ℝ}, q.PosSemidef → 0 ≤ K →
    (∀ v, |f v| ≤ K * ‖v‖ ^ k) → |∫ v, f v ∂gauss q| ≤ K * (C * √q.trace ^ k) := by
  obtain ⟨C, hC, H⟩ := exists_moment n k
  refine ⟨C, hC, fun {q f K} h hK l => (norm_integral_le_of_norm_le (f := f) ((integrable_norm_pow q k).const_mul K) (.of_forall l)).trans ?_⟩
  grw [integral_const_mul, H h]

abbrev normal : Measure ℝ := gaussianReal 0 (2 * π)⁻¹.toNNReal

theorem map_inner_gauss (h : q.PosSemidef) (ξ : Euc (Fin n)) : (gauss q).map (⟪ξ, ·⟫) = normal.map (√(ξ ⬝ᵥ q *ᵥ ξ) * ·) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  obtain ⟨t, rfl⟩ : ∃ s, t = 2 * π * s := ⟨t / (2 * π), by field_simp⟩
  calc _ = charFun (gauss q) ((2 * π) • t • ξ) := by
        rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_apply]
        simp [inner_smul_right, real_inner_comm, mul_assoc]
    _ = _ := by
        rw [charFun_gauss h, gaussianReal_map_const_mul, charFun_gaussianReal, Complex.ofReal_exp]
        congr 1
        have e : √(ξ ⬝ᵥ q *ᵥ ξ) ^ 2 = ξ ⬝ᵥ q *ᵥ ξ := sq_sqrt (Tube.quad_nonneg h ξ)
        simp only [NNReal.coe_mul, NNReal.coe_mk, e, Real.coe_toNNReal _ (inv_pos.2 two_pi_pos).le, WithLp.ofLp_smul, mulVec_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]
        push_cast
        field_simp
        ring

theorem integral_inner_gauss (h : q.PosSemidef) (ξ : Euc (Fin n)) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ v, f ⟪ξ, v⟫ ∂gauss q = ∫ x, f (√(ξ ⬝ᵥ q *ᵥ ξ) * x) ∂normal := by
  rw [← integral_map (by fun_prop) hf.aestronglyMeasurable, map_inner_gauss h, integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem normal_thin {f : ℝ → ℝ} {δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ) (pos : ∀ x, 0 ≤ f x) (le : ∀ x, f x ≤ 1) (h : ∀ x, δ ≤ |x| → f x = 0) :
    s * ∫ x, f (s * x) ∂normal ≤ 2 * δ := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa
  rw [← le_div_iff₀' hs, integral_gaussianReal_eq_integral_smul (toNNReal_pos.2 (by positivity)).ne']
  calc _ ≤ ∫ x : ℝ, (Metric.ball 0 (δ / s)).indicator (fun _ => (1 : ℝ)) x := by
        refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (gaussianPDFReal_nonneg ..) (pos _))
          ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball) (.of_forall fun x => ?_)
        rcases lt_or_ge |x| (δ / s) with l | l
        · rw [Set.indicator_of_mem (by simpa)]
          refine (mul_le_of_le_one_left (pos _) ?_).trans (le _)
          rw [gaussianPDFReal, Real.coe_toNNReal _ (by positivity), mul_inv_cancel₀ two_pi_pos.ne', sqrt_one, inv_one, one_mul, exp_le_one_iff,
            neg_div, neg_nonpos]
          positivity
        · simp [l, h (s * x) (by rwa [abs_mul, abs_of_pos hs, ← div_le_iff₀' hs])]
    _ = _ := by
        rw [integral_indicator_const _ measurableSet_ball, volume_real_ball (by positivity)]
        simp [mul_div_assoc]

theorem gauss_thin (h : q.PosSemidef) (ξ : Euc (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ) (pos : ∀ v, 0 ≤ f v) (le : ∀ v, f v ≤ 1)
    (thin : ∀ v, δ ≤ |⟪ξ, v⟫| → f v = 0) : √(ξ ⬝ᵥ q *ᵥ ξ) * ∫ v, f v ∂gauss q ≤ 2 * δ := by
  let g (x : ℝ) : ℝ := if δ ≤ |x| then 0 else 1
  have m : Measurable g := .ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  refine le_trans ?_ (normal_thin (f := g) (sqrt_nonneg (ξ ⬝ᵥ q *ᵥ ξ)) hδ (by grind) (by grind) (by grind))
  rw [← integral_inner_gauss h ξ m]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall pos)
    (.of_bound (m.comp (by fun_prop)).aestronglyMeasurable 1 (.of_forall fun v => ?_)) (.of_forall fun v => ?_)) (sqrt_nonneg _)
  · dsimp only [g]; split_ifs <;> simp
  · dsimp only [g]; split_ifs with l
    exacts [(thin v l).le, le v]

theorem exists_trace_le (hn : n ≠ 0) (q : Matrix (Fin n) (Fin n) ℝ) : ∃ i, q.trace ≤ n * q i i := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨i, h⟩ := Finite.exists_max fun i => q i i
  exact ⟨i, by simpa [trace] using Finset.sum_le_card_nsmul .univ _ _ fun j _ => h j⟩

theorem gauss_small (hn : n ≠ 0) (h : q.PosSemidef) {w : ℝ} (hw : 0 ≤ w) (pos : ∀ v, 0 ≤ f v) (le : ∀ v, f v ≤ 1) (small : ∀ v, w ≤ ‖v‖ → f v = 0) :
    √q.trace * ∫ v, f v ∂gauss q ≤ √n * (2 * w) := by
  obtain ⟨i, l⟩ := exists_trace_le hn q
  have := gauss_thin h (EuclideanSpace.single i 1) hw pos le fun v l => small v (l.trans ((abs_real_inner_le_norm _ _).trans (by simp)))
  have p : 0 ≤ ∫ v, f v ∂gauss q := integral_nonneg pos
  grw [l, ← this]
  simp [mul_assoc]

end Grand.Entry
