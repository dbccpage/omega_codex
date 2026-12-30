import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.ExtensionByZero

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting
namespace CompactGroupMeans
variable {F : Type} [NormedField F] {n : ℕ} [IsUltrametricDist F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F] {μ : Measure F} {ψ : AddChar F ℂ} {δ : Fˣ}

theorem int (S : IsSelfDual μ ψ δ) (c : GL (Fin n) F → ℂ) (hc : Continuous c) (hm : Moderate c) :
    ∀ᶠ s in comap Complex.re atTop, LocallyIntegrable (weighted c s) (mat μ n) := by
  obtain ⟨C, N, C0, h⟩ := hm.nonneg
  have := S.haarMat n
  refine (eventually_ge_atTop (((n : ℝ) + 1) / 2 + N)).comap Complex.re |>.mono fun s hs => ?_
  have h0 : 0 ≤ s.re - ((n : ℝ) + 1) / 2 - N := by linarith
  have cb : Continuous fun x : Mx n F => C * max (‖x‖ * ‖(of x).det‖) ‖of.symm (of x).adjugate‖ ^ N * ‖(of x).det‖ ^ (s.re - ((n : ℝ) + 1) / 2 - N) :=
    (continuous_const.mul (((continuous_norm.mul continuous_det.norm).max continuous_adj.norm).pow N)).mul (continuous_det.norm.rpow_const fun _ => .inr h0)
  refine cb.locallyIntegrable.mono (measurable_weighted hc s).aestronglyMeasurable (.of_forall fun x => ?_)
  rcases det_eq_zero_or_exists_mx x with h0 | ⟨g, rfl⟩
  · simp [weighted_zero _ _ h0]; positivity
  have d : 0 < ‖(of (mx g)).det‖ := norm_pos_iff.2 (det_mx_ne_zero g)
  refine le_trans ?_ (le_abs_self _)
  have e1 : ‖dp s (mx g)‖ = ‖(of (mx g)).det‖ ^ N * ‖(of (mx g)).det‖ ^ (s.re - ((n : ℝ) + 1) / 2 - N) := by
    rw [dp, Complex.norm_exp, ← Real.rpow_natCast, ← Real.rpow_add d, Real.rpow_def_of_pos d]
    congr 1
    rw [Complex.re_mul_ofReal, mul_comm]; simp
  have e2 : max (‖mx g‖ * ‖(of (mx g)).det‖) ‖of.symm (of (mx g)).adjugate‖ = max ‖mx g‖ ‖mx g⁻¹‖ * ‖(of (mx g)).det‖ := by
    rw [max_mul_of_nonneg _ _ d.le, toMatrix_inv_eq_inv, inv_eq, norm_smul, norm_inv, mul_right_comm, inv_mul_cancel₀ d.ne', _root_.one_mul]
  rw [weighted_toMatrix, norm_mul, e1, e2, mul_pow, ← _root_.mul_assoc, ← _root_.mul_assoc]
  gcongr
  exact h g

theorem weak {X V : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [AddCommGroup V] [Module ℂ V] (m : Measure X) [IsFiniteMeasure m] {B : Set X}
    (hB : IsCompact B) (ae : ∀ᵐ k ∂m, k ∈ B) (f : X → V) (hf : IsLocallyConstant fun k : B => f k) :
    ∃ w, ∀ l : Module.Dual ℂ V, Integrable (fun k => l (f k)) m ∧ l w = ∫ k, l (f k) ∂m := by
  have := isCompact_iff_compactSpace.1 hB
  let A (v : V) : Set X := Subtype.val '' {k : B | f k = v}
  have hA v : MeasurableSet (A v) := (MeasurableEmbedding.subtype_coe hB.measurableSet).measurableSet_image.2 (hf.isOpen_fiber v).measurableSet
  refine ⟨∑ v ∈ hf.range_finite.toFinset, (m.real (A v) : ℂ) • v, fun l => ?_⟩
  have e : (fun k => l (f k)) =ᵐ[m] fun k => ∑ v ∈ hf.range_finite.toFinset, (A v).indicator (fun _ => l v) k := by
    filter_upwards [ae] with k hk
    rw [Finset.sum_eq_single_of_mem (f k) (by simp only [Set.Finite.mem_toFinset]; exact ⟨⟨k, hk⟩, rfl⟩), Set.indicator_of_mem]
    · exact ⟨⟨k, hk⟩, rfl, rfl⟩
    · intro v _ hv
      refine Set.indicator_of_notMem ?_ _
      rintro ⟨k', h, rfl⟩
      exact hv h.symm
  have i v : Integrable ((A v).indicator fun _ => l v) m := (integrable_const _).indicator (hA v)
  refine ⟨(integrable_finset_sum _ fun v _ => i v).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_finset_sum _ fun v _ => i v]
  simp [integral_indicator_const _ (hA _)]

theorem swap {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (m : Measure X) [IsProbabilityMeasure m] (ν : Measure Y) [SFinite ν] (T : X → Y → Y)
    (hT : Measurable (Function.uncurry T)) (h : ∀ᵐ k ∂m, MeasurePreserving (T k) ν ν) (G : Y → ℂ) (hG : Measurable G) (hi : Integrable G ν) :
    ∫ y, ∫ k, G (T k y) ∂m ∂ν = ∫ y, G y ∂ν := by
  have key {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Y → E) (hG : AEStronglyMeasurable G ν) : ∀ᵐ k ∂m, ∫ y, G (T k y) ∂ν = ∫ y, G y ∂ν := by
    filter_upwards [h] with k hk
    rw [← integral_map hk.measurable.aemeasurable (by rwa [hk.map_eq]), hk.map_eq]
  rw [← integral_integral_swap, integral_congr_ae (key G hi.1)]
  · simp
  refine (integrable_prod_iff (hG.comp hT).aestronglyMeasurable).2 ⟨h.mono fun k hk => hk.integrable_comp_of_integrable hi, ?_⟩
  exact (integrable_const _).congr ((key (fun y => ‖G y‖) hi.1.norm).mono fun k hk => hk.symm)

variable (H : Basic n μ ψ δ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
include H ht
theorem norm_le {k : Mx n F} (hk : ‖k - one‖ ≤ t) : ‖k‖ ≤ 1 := by
  rw [← sub_add_cancel k one]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hk.trans ht.2.le) norm_one_le)
theorem norm_det_eq_one_of_norm_sub_one_le {k : Mx n F} (hk : ‖k - one‖ ≤ t) : ‖(of k).det‖ = 1 := (H.unit k (hk.trans_lt ht.2)).1
theorem det_ne_zero_of_norm_sub_one_le {k : Mx n F} (hk : ‖k - one‖ ≤ t) : (of k).det ≠ 0 := fun e => by simpa [e] using norm_det_eq_one_of_norm_sub_one_le H ht hk
theorem inv_mem {k : Mx n F} (hk : ‖k - one‖ ≤ t) : ‖inv k - one‖ ≤ t := (H.unit k (hk.trans_lt ht.2)).2.trans hk
theorem mul_mem {k k' : Mx n F} (hk : ‖k - one‖ ≤ t) (hk' : ‖k' - one‖ ≤ t) : ‖mul k k' - one‖ ≤ t := by
  rw [show mul k k' - one = mul k (k' - one) + (k - one) by rw [mul_sub, mul_one]; abel]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((H.norm _ _).trans ?_) hk)
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le H ht hk)).trans hk'
theorem one_mem : ‖(one : Mx n F) - one‖ ≤ t := by simpa using ht.1.le
def U : OpenSubgroup (GL (Fin n) F) where
  carrier := {k | ‖mx k - one‖ ≤ t}
  one_mem' := one_mem H ht
  mul_mem' := mul_mem H ht
  inv_mem' h := by rw [Set.mem_setOf_eq, toMatrix_inv_eq_inv]; exact inv_mem H ht h
  isOpen' := by simpa [Metric.closedBall, dist_eq_norm] using (IsUltrametricDist.isOpen_closedBall (one : Mx n F) ht.1.ne').preimage continuous_toMatrix₃
theorem haar (S : IsSelfDual μ ψ δ) : ∃ m : Measure (Mx n F), IsProbabilityMeasure m ∧ (∀ᵐ k ∂m, ‖k - one‖ ≤ t) ∧
    ∀ a b, ‖a - one‖ ≤ t → ‖b - one‖ ≤ t → ∀ f : Mx n F → ℂ, ∫ k, f (mul (mul a k) b) ∂m = ∫ k, f k ∂m := by
  have := S.haarMat n
  have hB : MeasurableSet (Metric.closedBall (one : Mx n F) t) := measurableSet_closedBall
  refine ⟨ProbabilityTheory.cond (mat μ n) (Metric.closedBall one t), ProbabilityTheory.cond_isProbabilityMeasure_of_finite (Metric.measure_closedBall_pos _ _ ht.1).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne, (ProbabilityTheory.ae_cond_mem hB).mono fun k hk => by simpa [dist_eq_norm] using hk, fun a b ha hb f => ?_⟩
  simp only [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hB]
  rw [← H.integral_twoSided (g := a) (h := b) (by simp [norm_det_eq_one_of_norm_sub_one_le H ht ha, norm_det_eq_one_of_norm_sub_one_le H ht hb]) (Set.indicator _ f)]
  congr 2 with k
  simp only [Set.indicator, Metric.mem_closedBall, dist_eq_norm]
  refine if_congr ⟨fun h => mul_mem H ht (mul_mem H ht ha h) hb, fun h => ?_⟩ rfl rfl
  have := mul_mem H ht (mul_mem H ht (inv_mem H ht ha) h) (inv_mem H ht hb)
  rwa [show mul (mul (inv a) (mul (mul a k) b)) (inv b) = k from (twoSided (det_ne_zero_of_norm_sub_one_le H ht ha) (det_ne_zero_of_norm_sub_one_le H ht hb)).left_inv k] at this
theorem transform_right {Φ : Mx n F → ℂ} (h : ∀ k, ‖k - one‖ ≤ t → ∀ y, Φ (mul k y) = Φ y) {k : Mx n F} (hk : ‖k - one‖ ≤ t) (y : Mx n F) :
    transform μ ψ Φ (mul y k) = transform μ ψ Φ y := by
  rw [transform, transform, ← H.integral_twoSided (g := k) (h := one) (by simp [norm_det_eq_one_of_norm_sub_one_le H ht hk]) fun x => Φ x * ψ (of x * of y).trace]
  simp only [mul_one, h k hk, of_mul]
  congr 1 with x
  rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
end CompactGroupMeans
open CompactGroupMeans

theorem s_means (h1 : St_basic) (h2 : TestFunctionProperties) : St_means := fun F _ _ _ _ _ μ ψ δ n S n0 => by
  have H : Basic n μ ψ δ := h1 F μ ψ δ n S n0
  have T : Tests n μ ψ δ := h2 F μ ψ δ n S n0
  have := S.haarMat n
  refine ⟨int S, fun V _ _ π sm t ht => ?_⟩
  obtain ⟨m, _, ae, hm⟩ := haar H ht S
  have ex (x : V) := weak m (isCompact_closedBall (one : Mx n F) t) (ae.mono fun k hk => by simpa [dist_eq_norm] using hk) (fun k => π (gl k) x)
    ((sm x).locallyConstant.comp_continuous (continuous_gl continuous_subtype_val fun a => det_ne_zero_of_norm_sub_one_le H ht (mem_closedBall_iff_norm.1 a.2)))
  choose p hi hp using ex
  have sep {x y : V} (h : ∀ l : Module.Dual ℂ V, l x = l y) : x = y := sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => by rw [map_sub, h, sub_self])
  let P : V →ₗ[ℂ] V := ⟨⟨p, fun x y => sep fun l => by simp [hp, integral_add (hi x l) (hi y l)]⟩, fun a x => sep fun l => by simp [hp, integral_const_mul]⟩
  have hP x (l : Module.Dual ℂ V) : l (P x) = ∫ k, l (π (gl k) x) ∂m := hp x l
  have mg {k : Mx n F} (hk : ‖k - one‖ ≤ t) : mx (gl k) = k := mx_gl_of_det_ne_zero (det_ne_zero_of_norm_sub_one_le H ht hk)
  have hc l x g : coef π (l ∘ₗ P) x g = ∫ k, coef π l x (gl k * g) ∂m := by simp [coef, hP]
  refine ⟨U H ht, P, fun _ => .rfl, fun k hk => ⟨?_, ?_⟩, fun l x h => ?_, fun l x h => ⟨?_, fun Φ hΦ hl => ?_⟩⟩
  · refine LinearMap.ext fun x => sep fun l => ?_
    rw [hP, ← hm _ _ hk (one_mem H ht)]
    refine (hP x (l ∘ₗ π k)).trans (integral_congr_ae (ae.mono fun y hy => ?_))
    dsimp only
    rw [mul_one, ← mg hy, ← toMatrix_mul_eq_mul, gl_toMatrix, gl_toMatrix]; simp
  · refine LinearMap.ext fun x => sep fun l => ?_
    rw [hP, ← hm _ _ (one_mem H ht) hk]
    refine (hP _ l).trans (integral_congr_ae (ae.mono fun y hy => ?_))
    dsimp only
    rw [one_mul, ← mg hy, ← toMatrix_mul_eq_mul, gl_toMatrix, gl_toMatrix]; simp
  · rw [hP, integral_congr_ae (g := fun _ => l x) (ae.mono fun y hy => h _ (show ‖mx (gl y) - one‖ ≤ t by rwa [mg hy]))]; simp
  · obtain ⟨C, N, C0, h⟩ := h.nonneg
    refine ⟨C, N, fun g => ?_⟩
    rw [hc]
    refine (norm_integral_le_of_norm_le_const (C := C * max ‖mx g‖ ‖mx g⁻¹‖ ^ N) (ae.mono fun k hk => (h _).trans ?_)).trans (by simp [mx])
    rw [_root_.mul_inv_rev, toMatrix_mul_eq_mul, toMatrix_mul_eq_mul, toMatrix_inv_eq_inv (gl k), mg hk]
    gcongr
    · exact (H.norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_le H ht hk))
    · exact (H.norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_le H ht (inv_mem H ht hk)))
  have c1 := (sm x).continuous l
  have c2 : Continuous (inverted (coef π l x)) := c1.comp continuous_inv
  have hΨ := (T.inversion Φ hΦ).1
  filter_upwards [int S _ c1 h, int S _ c2 h.inverted] with s i1 i2
  constructor
  · rw [zeta, zeta, ← swap m (mat μ n) mul (continuous_mul continuous_fst continuous_snd).measurable (ae.mono fun k hk => H.left (norm_det_eq_one_of_norm_sub_one_le H ht hk)) (fun y => Φ y * weighted (coef π l x) s y)
      (hΦ.continuous.measurable.mul (measurable_weighted c1 s)) (hΦ.integrable_mul i1)]
    congr 1 with y
    rcases det_eq_zero_or_exists_mx y with h0 | ⟨g, rfl⟩
    · simp [weighted_zero, h0]
    rw [weighted_toMatrix, hc, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (ae.mono fun k hk => ?_)
    dsimp only
    rw [hl k hk, dp_congr s (y := mul k (mx g)) (by rw [of_mul, det_mul, norm_mul, norm_det_eq_one_of_norm_sub_one_le H ht hk, _root_.one_mul]), ← mg hk, ← toMatrix_mul_eq_mul, weighted_toMatrix, gl_toMatrix]
  · rw [zeta, zeta, ← swap m (mat μ n) (fun k y => mul y (inv k))
      ((continuous_mul continuous_snd continuous_fst).measurable.comp (measurable_inv.prodMap measurable_id)) (ae.mono fun k hk => H.right (norm_det_eq_one_of_norm_sub_one_le H ht (inv_mem H ht hk)))
      (fun y => transform μ ψ Φ y * weighted (inverted (coef π l x)) s y)
      (hΨ.continuous.measurable.mul (measurable_weighted c2 s)) (hΨ.integrable_mul i2)]
    congr 1 with y
    rcases det_eq_zero_or_exists_mx y with h0 | ⟨g, rfl⟩
    · simp [weighted_zero, h0]
    rw [weighted_toMatrix, inverted, hc, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (ae.mono fun k hk => ?_)
    dsimp only
    rw [transform_right H ht hl (inv_mem H ht hk), dp_congr s (y := mul (mx g) (inv k)) (by rw [of_mul, det_mul, norm_mul, norm_det_eq_one_of_norm_sub_one_le H ht (inv_mem H ht hk), _root_.mul_one]),
      ← mg hk, ← toMatrix_inv_eq_inv, ← toMatrix_mul_eq_mul, weighted_toMatrix, gl_toMatrix, inverted, _root_.mul_inv_rev, inv_inv]

end WeightedShifting
