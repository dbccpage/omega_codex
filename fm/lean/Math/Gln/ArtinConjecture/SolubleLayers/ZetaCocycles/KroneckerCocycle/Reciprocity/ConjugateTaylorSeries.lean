import Mathlib
noncomputable section
open Filter Topology Finset
namespace ArtinSoluble.Z.K.Recip

section
variable {E E' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E'] {f g : E → ℂ} {v : E} {m : ℕ}

def Ent (f : E → ℂ) : Prop := ∀ v, Differentiable ℂ fun t : ℂ => f (t • v)

def coef (f : E → ℂ) (v : E) (m : ℕ) : ℂ := iteratedDeriv m (fun t : ℂ => f (t • v)) 0 / m.factorial

theorem coef_add (hf : Ent f) (hg : Ent g) : coef (f + g) v m = coef f v m + coef g v m := by
  rw [coef, coef, coef, ← add_div, ← iteratedDeriv_add (hf v).contDiff.contDiffAt (hg v).contDiff.contDiffAt]; rfl

theorem coef_mul (hf : Ent f) (hg : Ent g) : coef (f * g) v m = ∑ i ∈ range (m + 1), coef f v i * coef g v (m - i) := by
  refine (congrArg (· / (m.factorial : ℂ)) (iteratedDeriv_mul (hf v).contDiff.contDiffAt (hg v).contDiff.contDiffAt)).trans ?_
  simp only [sum_div]
  refine sum_congr rfl fun i hi => ?_
  have : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [Nat.cast_choose _ (mem_range_succ_iff.1 hi), coef, coef]; field_simp

theorem coef_const (c : ℂ) : coef (algebraMap ℂ (E → ℂ) c) v m = if m = 0 then c else 0 := by
  simp only [coef, Pi.algebraMap_apply, iteratedDeriv_const]; split_ifs <;> simp [*]

theorem coef_comp (A : E' →ₗ[ℂ] E) (v : E') : coef (fun z => f (A z)) v m = coef f (A v) m := by simp [coef]

theorem coef_smul (hf : Ent f) (c : ℂ) : coef f (c • v) m = c ^ m * coef f v m := by
  simp only [coef, smul_smul, mul_comm _ c]
  rw [iteratedDeriv_comp_const_mul (hf v).contDiff]; simp [mul_div_assoc]

theorem coef_of_hasSum {a : ℕ → ℂ} (h : ∀ t : ℂ, HasSum (fun m => t ^ m * a m) (f (t • v))) : coef f v m = a m := by
  have : HasFPowerSeriesAt (fun t : ℂ => f (t • v)) (.ofScalars ℂ a) 0 :=
    hasFPowerSeriesAt_iff.2 (.of_forall fun t => by simpa using h t)
  simpa [coef] using congrArg (·.coeff m) (this.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries this)

theorem Ent.hasSum (hf : Ent f) (v : E) : HasSum (fun m => coef f v m) (f v) := by
  simpa [coef, div_eq_inv_mul] using Complex.hasSum_taylorSeries_of_entire (hf v) 0 1

variable (s : ℂ ≃+* ℂ)

def ok : Subalgebra ℂ (E → ℂ) where
  carrier := {f | Ent f ∧ ∀ v, Summable fun m => s (coef f v m)}
  add_mem' h k := ⟨fun v => (h.1 v).add (k.1 v), fun v => by simpa only [coef_add h.1 k.1, map_add] using (h.2 v).add (k.2 v)⟩
  mul_mem' h k := ⟨fun v => (h.1 v).mul (k.1 v), fun v => by
    simp only [coef_mul h.1 k.1, map_sum, map_mul]
    exact (summable_norm_sum_mul_range_of_summable_norm (h.2 v).norm (k.2 v).norm).of_norm⟩
  algebraMap_mem' c := ⟨fun _ => differentiable_const c, fun v =>
    (hasSum_single 0 fun m hm => by rw [coef_const, if_neg hm, map_zero]).summable⟩

def cj (f : E → ℂ) (v : E) : ℂ := s.symm (∑' m, s (coef f v m))

def maj (M : ℕ) (f : E → ℂ) (v : E) : ℝ := ∑ m ∈ range M, ‖s (coef f v m)‖

theorem majorant_nonneg₂ : 0 ≤ maj s m f v := by unfold maj; positivity

def bdd (T : ℕ → E → Prop) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | Ent f ∧ ∃ C, ∀ M v, T M v → maj s M f v ≤ C}
  add_mem' := fun ⟨h, C, a⟩ ⟨k, D, b⟩ => ⟨fun v => (h v).add (k v), C + D, fun M v t => le_trans (by
    simp only [maj, coef_add h k, map_add, ← sum_add_distrib]
    exact sum_le_sum fun _ _ => norm_add_le _ _) (add_le_add (a M v t) (b M v t))⟩
  mul_mem' {f g} := fun ⟨h, C, a⟩ ⟨k, D, b⟩ => ⟨fun v => (h v).mul (k v), C * D, fun M v t => le_trans (by
    simp only [maj, coef_mul h k, map_sum, map_mul]
    refine (sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_
    rw [sum_range_diag_flip M fun i j => ‖s (coef f v i) * s (coef g v j)‖, sum_mul_sum]
    simp only [norm_mul]
    exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) fun _ _ _ => by positivity)
    (mul_le_mul (a M v t) (b M v t) (majorant_nonneg₂ s) ((majorant_nonneg₂ s).trans (a M v t)))⟩
  algebraMap_mem' c := ⟨fun _ => differentiable_const c, ‖s c‖, fun M v _ => by
    simp only [maj, coef_const]; cases M <;> simp [sum_range_succ']⟩

variable {s}

theorem conjugateSeries_add (h : f ∈ ok s) (k : g ∈ ok s) : cj s (f + g) v = cj s f v + cj s g v := by
  simp only [cj, coef_add h.1 k.1, map_add, (h.2 v).tsum_add (k.2 v)]

theorem conjugateSeries_mul (h : f ∈ ok s) (k : g ∈ ok s) : cj s (f * g) v = cj s f v * cj s g v := by
  rw [cj, cj, cj, ← map_mul, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (h.2 v).norm (k.2 v).norm]
  simp only [coef_mul h.1 k.1, map_sum, map_mul]

theorem conjugateSeries_const (c : ℂ) : cj s (algebraMap ℂ (E → ℂ) c) v = c := by
  simp only [cj, coef_const, apply_ite s]; simp

theorem conjugateSeries_smul (h : f ∈ ok s) (c : ℂ) : cj s (c • f) v = c * cj s f v := by
  rw [Algebra.smul_def, conjugateSeries_mul (Subalgebra.algebraMap_mem _ c) h, conjugateSeries_const]

theorem conjugateSeries_pow (h : f ∈ ok s) (n : ℕ) : cj s (f ^ n) v = cj s f v ^ n := by
  induction n with
  | zero => simpa using conjugateSeries_const (s := s) (v := v) 1
  | succ n ih => rw [pow_succ, conjugateSeries_mul (pow_mem h n) h, ih, pow_succ]

theorem conjugateSeries_sum {I : Type} (t : Finset I) {f : I → E → ℂ} (h : ∀ i, f i ∈ ok s) :
    cj s (∑ i ∈ t, f i) v = ∑ i ∈ t, cj s (f i) v := by
  induction t using Finset.cons_induction with
  | empty => simpa using conjugateSeries_const (s := s) (v := v) 0
  | cons a t _ ih => rw [sum_cons, sum_cons, conjugateSeries_add (h a) (sum_mem fun i _ => h i), ih]

theorem conjugateSeries_apply_zero : cj s f 0 = f 0 :=
  .trans (by simp [cj, coef]) (conjugateSeries_const (s := s) (v := (0 : E)) (f 0))

theorem conjugateSeries_comp_linearMap (A : E' →ₗ[ℂ] E) (v : E') : cj s (fun z => f (A z)) v = cj s f (A v) := by simp only [cj, coef_comp]

theorem comp_linearMap_mem_conjugable (h : f ∈ ok s) (A : E' →ₗ[ℂ] E) : (fun z => f (A z)) ∈ ok s :=
  ⟨fun v => by simpa using h.1 (A v), fun v => by simpa only [coef_comp] using h.2 (A v)⟩

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ}

theorem ent (h : ∀ z, AnalyticAt ℂ f z) : Ent f := fun v =>
  Differentiable.comp (g := f) (fun z => (h z).differentiableAt) (differentiable_id.smul_const v)

theorem coef_eq (h : ∀ z, AnalyticAt ℂ f z) (v : E) (m : ℕ) :
    coef f v m = ((m.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ m f 0) fun _ => v := by
  have := (ContinuousLinearMap.toSpanSingleton ℂ v).iteratedFDeriv_comp_right (n := ⊤)
    (AnalyticOnNhd.contDiff fun z _ => h z) 0 (i := m) le_top
  have e : (fun t : ℂ => f (t • v)) = f ∘ ContinuousLinearMap.toSpanSingleton ℂ v := rfl
  rw [coef, iteratedDeriv, e, this]; simp [div_eq_inv_mul]

theorem cauchy (h : ∀ z, AnalyticAt ℂ f z) {δ C : ℝ} (hδ : 0 < δ) (n : ℕ) (x : E)
    (hC : ∀ y, dist y x ≤ n * δ → ‖f y‖ ≤ C) : ‖iteratedFDeriv ℂ n f x‖ ≤ C * (2 / δ) ^ n := by
  induction n generalizing x with
  | zero => simpa using hC
  | succ n ih =>
    have k : ∀ y ∈ Metric.ball x δ, ‖iteratedFDeriv ℂ n f y‖ ≤ C * (2 / δ) ^ n := fun y hy =>
      ih y fun z hz => hC z (by push_cast; linarith [dist_triangle z y x, Metric.mem_ball.1 hy])
    rw [← norm_fderiv_iteratedFDeriv]
    exact (Complex.norm_fderiv_le_div_of_mapsTo_ball (AnalyticOnNhd.iteratedFDeriv (fun z _ => h z) n).differentiableOn
      (fun y hy => (dist_le_norm_add_norm _ _).trans (add_le_add (k y hy) (k x (Metric.mem_ball_self hδ)))) hδ).trans_eq (by ring)

theorem analytic_tsum {a : ℕ → E → ℂ} (ha : ∀ m z, AnalyticAt ℂ (a m) z) (hh : ∀ m (t : ℂ) v, a m (t • v) = t ^ m * a m v)
    (hb : ∀ R, ∃ C, ∀ m v, ‖v‖ ≤ R → ‖a m v‖ ≤ C) (z : E) : AnalyticAt ℂ (fun v => ∑' m, a m v) z := by
  let q : FormalMultilinearSeries ℂ E ℂ := fun m => (m.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ m (a m) 0
  have e : q.sum = fun v => ∑' m, a m v := funext fun v => tsum_congr fun m => by
    rw [← coef_eq (ha m), coef_of_hasSum (a := Pi.single m (a m v)), Pi.single_eq_same]
    intro t
    simpa [hh] using hasSum_single (f := fun i => t ^ i * (Pi.single m (a m v) : ℕ → ℂ) i) m fun i hi => by simp [hi]
  have hr : q.radius = ⊤ := top_unique <| ENNReal.le_of_forall_pos_nnreal_lt fun r hr _ => by
    obtain ⟨C, hC⟩ := hb (2 * r * Real.exp 1)
    have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0 (by rw [norm_zero]; positivity))
    refine q.le_radius_of_bound (C * Real.exp 1) fun m => ?_
    have := cauchy (ha m) (δ := 2 * r * Real.exp 1 / (m + 1)) (by positivity) m 0 fun y hy => hC m y (by
      rw [dist_zero_right, mul_div_left_comm] at hy
      exact hy.trans (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))))
    calc ‖q m‖ * r ^ m ≤ (m.factorial : ℝ)⁻¹ * (C * (2 / (2 * r * Real.exp 1 / (m + 1))) ^ m) * r ^ m := by
          simp only [q, norm_smul, norm_inv, Complex.norm_natCast]; gcongr
      _ = C * ((m + 1) ^ m / m.factorial) / Real.exp 1 ^ m := by simp only [div_pow, mul_pow]; field_simp
      _ ≤ C * Real.exp (m + 1) / Real.exp 1 ^ m := by gcongr; exact Real.pow_div_factorial_le_exp _ (by positivity) _
      _ = _ := by rw [Real.exp_add, Real.exp_one_pow]; field_simp
  exact e ▸ (q.hasFPowerSeriesOnBall (by simp [hr])).analyticAt_of_mem (by simp [hr])

theorem majorant {a : ℕ → E → ℝ} (hc : ∀ m, Continuous (a m)) (h0 : ∀ m v, 0 ≤ a m v)
    (h2 : ∀ m v, a m ((2 : ℂ) • v) = 2 ^ m * a m v)
    (h : ∀ C, ∃ C', ∀ M v, ∑ m ∈ range M, a m v ≤ C → ∑ m ∈ range M, a m ((2 : ℂ) • v) ≤ C') (R : ℝ) :
    ∃ C, ∀ M v, ‖v‖ ≤ R → ∑ m ∈ range M, a m v ≤ C := by
  have z : ∀ M, ∑ m ∈ range M, a m 0 ≤ a 0 0 := fun M => by
    have : ∀ m, a (m + 1) 0 = 0 := fun m =>
      eq_zero_of_mul_eq_self_left (one_lt_pow₀ one_lt_two m.succ_ne_zero).ne' (by rw [← h2, smul_zero])
    cases M <;> simp [sum_range_succ', h0, this]
  have c : ∀ M, Continuous fun v => ∑ m ∈ range M, a m v := by fun_prop
  obtain ⟨D, hD⟩ := h (a 0 0 + 2)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt D one_lt_two
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isOpen_lt (c K) (continuous_const (y := a 0 0 + 1))) 0 ((z K).trans_lt (lt_add_one _))
  have key : ∀ e : ℕ, ∃ C, ∀ M v, ‖v‖ < 2 ^ e * r → ∑ m ∈ range M, a m v ≤ C := fun e => by
    induction e with
    | zero =>
      refine ⟨a 0 0 + 2, fun M v hv => le_of_not_gt fun hgt => ?_⟩
      obtain ⟨w, hw, e⟩ := (convex_ball (0 : E) r).isPreconnected.intermediate_value (b := v) (Metric.mem_ball_self hr)
        (by simpa using hv) (c M).continuousOn ⟨by linarith [z M], hgt.le⟩
      have h1 : ∑ m ∈ range M ∩ range K, a m w < a 0 0 + 1 :=
        (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => h0 _ _).trans_lt (hb hw)
      have h3 : 2 ^ K * ∑ m ∈ range M \ range K, a m w ≤ D := by
        rw [mul_sum]
        refine (sum_le_sum fun m hm => ?_).trans
          ((sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => h0 _ _).trans (hD M w e.le))
        rw [h2]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by simpa using (mem_sdiff.1 hm).2)) (h0 _ _)
      have := (sum_inter_add_sum_sdiff (range M) (range K) (a · w)).trans e
      nlinarith [pow_pos (two_pos (α := ℝ)) K]
    | succ e ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨C', hC'⟩ := h C
      refine ⟨C', fun M v hv => ?_⟩
      simpa using hC' M _ (hC M ((2 : ℂ)⁻¹ • v) (by rw [pow_succ] at hv; simp [norm_smul]; linarith))
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (R / r) one_lt_two
  exact (key e).imp fun C hC M v hv => hC M v (hv.trans_lt ((div_lt_iff₀ hr).1 he))

end

variable {J : Type} (s : ℂ ≃+* ℂ) {f : (J → ℂ) → ℂ}

def vs : (J → ℂ) ≃+ (J → ℂ) := .piCongrRight fun _ => s.symm.toAddEquiv

@[simp] theorem vs_apply_eq_symm (v : J → ℂ) (j : J) : vs s v j = s.symm (v j) := rfl
@[simp] theorem vs_vs_symm (v : J → ℂ) : vs s (vs s.symm v) = v := by ext; simp
theorem conjugateVector_smul (c : ℂ) (v : J → ℂ) : vs s (c • v) = s.symm c • vs s v := by ext; simp

def cjs (f : (J → ℂ) → ℂ) (v : J → ℂ) : ℂ := s (cj s f (vs s v))

theorem conjugateFunction_eq_tsum : cjs s f = fun v => ∑' m, s (coef f (vs s v) m) := by ext; simp [cjs, cj]
theorem conjugateFunction_apply_zero : cjs s f 0 = s (f 0) := by simp [cjs, conjugateSeries_apply_zero]

theorem map_coeff_conjugateVector_smul (h : Ent f) (m : ℕ) (t : ℂ) (v : J → ℂ) :
    s (coef f (vs s (t • v)) m) = t ^ m * s (coef f (vs s v) m) := by simp [conjugateVector_smul, coef_smul h]

variable [Fintype J]

theorem analytic_coef (h : ∀ z, AnalyticAt ℂ f z) (m : ℕ) (z : J → ℂ) : AnalyticAt ℂ (fun v => s (coef f (vs s v) m)) z := by
  classical
  simp only [coef_eq h]
  generalize (m.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ m f 0 = B
  have : ∀ v : J → ℂ, s (B fun _ => vs s v) = ∑ r : Fin m → J, (∏ i, v (r i)) * s (B fun i => Pi.single (r i) 1) := fun v => by
    rw [pi_eq_sum_univ' (vs s v), B.map_sum]; simp [B.map_smul_univ]
  simp only [this]
  exact Finset.analyticAt_fun_sum _ fun r _ => (Finset.analyticAt_fun_prod _ fun i _ =>
    (ContinuousLinearMap.proj (R := ℂ) (r i)).analyticAt z).mul analyticAt_const

structure Nice (f : (J → ℂ) → ℂ) : Prop where
  self : ∀ z, AnalyticAt ℂ f z
  ok : f ∈ ok s
  conj : ∀ z, AnalyticAt ℂ (cjs s f) z

theorem nice_of_mem_adjoin_of_duplication (B : Finset ((J → ℂ) → ℂ)) (hB : ∀ f ∈ B, ∀ z, AnalyticAt ℂ f z)
    (hd : ∀ f ∈ B, (fun z => f ((2 : ℂ) • z)) ∈ Algebra.adjoin ℂ (B : Set ((J → ℂ) → ℂ)))
    (hf : f ∈ Algebra.adjoin ℂ (B : Set ((J → ℂ) → ℂ))) (ha : ∀ z, AnalyticAt ℂ f z) : Nice s f := by
  have le : ∀ C, Algebra.adjoin ℂ (B : Set ((J → ℂ) → ℂ)) ≤ bdd s fun M v => ∑ m ∈ range M, ∑ f ∈ B, ‖s (coef f v m)‖ ≤ C :=
    fun C => Algebra.adjoin_le fun f hf => ⟨ent (hB f hf), C, fun M v h =>
      (sum_le_sum fun m _ => single_le_sum (f := fun f => ‖s (coef f v m)‖) (fun _ _ => norm_nonneg _) hf).trans h⟩
  have key : ∀ R, ∃ C, ∀ M v, ‖v‖ ≤ R → maj s M f (vs s v) ≤ C := fun R => by
    obtain ⟨C, hC⟩ := majorant (a := fun m v => ∑ f ∈ B, ‖s (coef f (vs s v) m)‖)
      (fun m => continuous_finset_sum _ fun f hf =>
        (continuous_iff_continuousAt.2 fun z => (analytic_coef s (hB f hf) m z).continuousAt).norm)
      (fun _ _ => by positivity)
      (fun m v => by rw [mul_sum]; exact sum_congr rfl fun f hf => by simp [map_coeff_conjugateVector_smul s (ent (hB f hf))])
      (fun C => by
        choose! D hD using fun f hf => (le C (hd f hf)).2
        refine ⟨∑ f ∈ B, D f, fun M v h => sum_comm.trans_le (sum_le_sum fun f hf => le_of_eq_of_le ?_ (hD f hf M _ h))⟩
        simp only [maj, coef, conjugateVector_smul, map_ofNat, smul_comm (2 : ℂ)]) R
    exact (le C hf).2.imp fun D hD M v hv => hD M _ (hC M v hv)
  refine ⟨ha, ⟨ent ha, (vs s).surjective.forall.2 fun v => ?_⟩, ?_⟩
  · obtain ⟨C, hC⟩ := key ‖v‖
    exact .of_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) fun M => hC M v le_rfl)
  · rw [conjugateFunction_eq_tsum]
    exact analytic_tsum (analytic_coef s ha) (map_coeff_conjugateVector_smul s (ent ha)) fun R => (key R).imp fun C hC m v hv =>
      (single_le_sum (f := fun m => ‖s (coef f (vs s v) m)‖) (fun _ _ => norm_nonneg _) (self_mem_range_succ m)).trans (hC _ v hv)

variable {s}

theorem Nice.coeff_conjugateFunction (h : Nice s f) (v : J → ℂ) (m : ℕ) : coef (cjs s f) v m = s (coef f (vs s v) m) :=
  coef_of_hasSum (a := fun m => s (coef f (vs s v) m)) fun t => by
    simp only [← map_coeff_conjugateVector_smul s h.ok.1, conjugateFunction_eq_tsum]; exact (h.ok.2 _).hasSum

theorem Nice.fderiv (h : Nice s f) (v : J → ℂ) : fderiv ℂ (cjs s f) 0 v = s (fderiv ℂ f 0 (vs s v)) := by
  simpa [coef_eq h.self, coef_eq h.conj] using h.coeff_conjugateFunction v 1

theorem Nice.cjs_mem_ok_symm (h : Nice s f) : cjs s f ∈ Recip.ok s.symm :=
  ⟨ent h.conj, fun v => by simpa [h.coeff_conjugateFunction] using (h.ok.1.hasSum _).summable⟩

theorem Nice.conjugateSeries_symm_conjugateFunction (h : Nice s f) (v : J → ℂ) : cj s.symm (cjs s f) (vs s.symm v) = s (f v) := by
  simp [cj, h.coeff_conjugateFunction, (h.ok.1.hasSum v).tsum_eq]

end ArtinSoluble.Z.K.Recip
