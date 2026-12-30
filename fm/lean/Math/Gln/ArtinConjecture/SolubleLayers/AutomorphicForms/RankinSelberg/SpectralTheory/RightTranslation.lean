import Mathlib
noncomputable section
open Filter Topology MeasureTheory Function
namespace ArtinSoluble.X.A12.P3.SmoothApproximation

section
variable {G X E : Type} [MeasurableSpace G] {μ : Measure G} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

theorem riesz [FirstCountableTopology X] {T : X → Lp ℂ 2 μ} {f : X → G → ℂ} (e : ∀ x, T x =ᵐ[μ] f x) (c : ∀ g, Continuous (f · g))
    {N} (n : ∀ x, ‖T x‖ = N) : Continuous T := by
  have sq {v : Lp ℂ 2 μ} {f} (e : v =ᵐ[μ] f) : Integrable (fun g => ‖f g‖ ^ 2) μ ∧ ∫ g, ‖f g‖ ^ 2 ∂μ = ‖v‖ ^ 2 := by
    refine ⟨((Lp.memLp v).ae_eq e).integrable_norm_pow two_ne_zero, ?_⟩
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (e.mono fun g e => by simp only [e, real_inner_self_eq_norm_sq])
  refine continuous_iff_continuousAt.2 fun y => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have d (x) := sq (f := fun g => f x g - f y g) ((Lp.coeFn_sub _ _).trans ((e x).sub (e y)))
  have i (x) := (d x).1.sub' (((sq (e x)).1.sub' (sq (e y)).1).const_mul 2)
  have := (continuous_of_dominated (fun x => (i x).pos_part.1) (fun x => .of_forall fun g => by
    rw [Real.norm_of_nonneg (le_max_right ..)]
    exact max_le (by nlinarith [norm_sub_le (f x g) (f y g), norm_nonneg (f x g - f y g), sq_nonneg (‖f x g‖ - ‖f y g‖)]) (by positivity))
    ((sq (e y)).1.const_mul 4) (.of_forall fun g => by have := c g; fun_prop)).sqrt.tendsto' y 0 (by simp)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => Real.le_sqrt_of_sq_le (le_of_eq_of_le ?_ (integral_mono (i x) (i x).pos_part fun _ => le_max_left ..))) this
  rw [integral_sub (d x).1 (((sq (e x)).1.sub' (sq (e y)).1).const_mul 2), integral_const_mul, integral_sub (sq (e x)).1 (sq (e y)).1,
    (d x).2, (sq (e x)).2, (sq (e y)).2, n, n]
  ring

theorem integral_mem (S : Submodule ℂ E) (cl : IsClosed S.carrier) {f : G → E} (h : ∀ g, f g ∈ S) : ∫ g, f g ∂μ ∈ S := by
  have : CompleteSpace (S.restrictScalars ℝ) := cl.completeSpace_coe
  rw [show ∫ g, f g ∂μ = _ from (S.restrictScalars ℝ).subtypeₗᵢ.integral_comp_comm fun g => ⟨f g, h g⟩]
  exact Subtype.prop _

theorem eLpNorm_mul [Group G] [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ] {D}
    (fd : IsFundamentalDomain Γ D μ) {w : G → ℂ} (hw : ∀ (a : Γ) g, w (a.1 * g) = w g) (h) :
    eLpNorm (fun g => w (g * h)) 2 (μ.restrict D) = eLpNorm w 2 (μ.restrict D) := by
  have m := measurePreserving_mul_right μ h
  have fd' : IsFundamentalDomain Γ _ μ := fd.preimage_of_equiv m.quasiMeasurePreserving bijective_id fun a g => mul_assoc a.1 g h
  have hm : AEStronglyMeasurable (fun g => w (g * h)) (μ.restrict D) ↔ AEStronglyMeasurable w (μ.restrict D) := by
    rw [fd.aestronglyMeasurable_on_iff fd' fun a g => by simp only [Subgroup.smul_def, smul_eq_mul, mul_assoc, hw],
      ← (m.restrict_preimage_emb (measurableEmbedding_mulRight h) D).map_eq, (measurableEmbedding_mulRight h).aestronglyMeasurable_map_iff]
    rfl
  by_cases h0 : AEStronglyMeasurable w (μ.restrict D)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable h0, eLpNorm_of_not_aestronglyMeasurable (mt hm.1 h0)]
  simp only [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top h0, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (hm.2 h0), eLpNorm']
  rw [fd.setLIntegral_eq fd' _ fun a g => by simp only [Subgroup.smul_def, smul_eq_mul, mul_assoc, hw],
    ← m.setLIntegral_comp_preimage_emb (measurableEmbedding_mulRight h) _ D]

variable [TopologicalSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] {β : G → ℂ}

theorem coe_integral [MeasurableSpace X] [BorelSpace X] [T2Space X] (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [SFinite ν] {K : Set X} (hK : IsCompact K)
    {T : X → Lp ℂ 2 μ} (c : Continuous T) {f : X → G → ℂ} (e : ∀ x, T x =ᵐ[μ] f x) (cf : Continuous (uncurry f)) :
    ⇑(∫ x in K, T x ∂ν) =ᵐ[μ] fun g => ∫ x in K, f x g ∂ν := by
  have i {s} (hs : IsCompact s) : Integrable (uncurry f) ((ν.restrict K).prod (μ.restrict s)) := by
    rw [Measure.prod_restrict]; exact cf.continuousOn.integrableOn_compact (hK.prod hs)
  have l := (Lp.memLp (∫ x in K, T x ∂ν)).locallyIntegrable one_le_two
  have l' : LocallyIntegrable (fun g => ∫ x in K, f x g ∂ν) μ := locallyIntegrable_iff.2 fun s hs => (i hs).integral_prod_right
  refine (ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' (l.sub l') fun s hs => ?_).mono fun _ => sub_eq_zero.1
  have ip := L2.inner_indicatorConstLp_one (𝕜 := ℂ) (μ := μ) hs.measurableSet hs.measure_ne_top
  rw [integral_sub' (l.integrableOn_isCompact hs) (l'.integrableOn_isCompact hs), sub_eq_zero, ← integral_integral_swap (i hs), ← ip,
    ← integral_inner (c.continuousOn.integrableOn_compact hK)]
  exact integral_congr_ae (.of_forall fun x => (ip _).trans (integral_congr_ae (e x).restrict))

theorem deriv_mem {T S : ℝ → Lp ℂ 2 μ} (c : Continuous S) {f f' : ℝ → G → ℂ} (e : ∀ t, T t =ᵐ[μ] f t) (e' : ∀ t, S t =ᵐ[μ] f' t)
    (cf : Continuous (uncurry f')) (d : ∀ g t, HasDerivAt (f · g) (f' t g) t) (H : Submodule ℂ (Lp ℂ 2 μ)) (cl : IsClosed H.carrier)
    (mem : ∀ t, T t ∈ H) : S 0 ∈ H := by
  refine cl.mem_of_tendsto (c.integral_hasStrictDerivAt 0 0).hasDerivAt.tendsto_slope_zero_right
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => H.smul_of_tower_mem _ ?_)
  rw [zero_add, intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_of_le ht.le, ← integral_Icc_eq_integral_Ioc]
  convert H.sub_mem (mem t) (mem 0)
  refine Lp.ext (((coe_integral volume isCompact_Icc c e' cf).trans (.of_forall fun g => ?_)).trans ((Lp.coeFn_sub _ _).trans ((e t).sub (e 0))).symm)
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d g t) ((cf.uncurry_right g).intervalIntegrable ..)

theorem exists_orbit' [Group G] [IsTopologicalGroup G] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] {Γ : Subgroup G} [Countable Γ] {D}
    (fd : IsFundamentalDomain Γ D μ) {w : G → ℂ} (c : Continuous w) (hw : ∀ (a : Γ) g, w (a.1 * g) = w g) (m : MemLp w 2 (μ.restrict D)) :
    ∃ T : G → Lp ℂ 2 (μ.restrict D), Continuous T ∧ (∀ h, T h =ᵐ[μ.restrict D] fun g => w (g * h)) ∧
      ∀ β : G → ℂ, Continuous β → HasCompactSupport β → ⇑(∫ h, β h • T h ∂μ) =ᵐ[μ.restrict D] fun g => ∫ h, β h * w (g * h) ∂μ := by
  have mem (h) : MemLp (fun g => w (g * h)) 2 (μ.restrict D) := memLp_iff.2 ((eLpNorm_mul fd hw h).trans_lt (memLp_iff.1 m))
  have e (h) := (mem h).coeFn_toLp
  have cT := riesz e (fun _ => by fun_prop) (N := (eLpNorm w 2 (μ.restrict D)).toReal) fun h => by rw [Lp.norm_toLp, eLpNorm_mul fd hw]
  refine ⟨_, cT, e, fun β cβ s => ?_⟩
  have := coe_integral μ s (T := fun h => β h • (mem h).toLp) (cβ.smul cT) (f := fun h g => β h * w (g * h))
    (fun h => (Lp.coeFn_smul ..).trans ((e h).const_smul (β h))) (by fun_prop)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h => by simp [image_eq_zero_of_notMem_tsupport h]] at this
  exact this.trans (.of_forall fun g => setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h => by simp [image_eq_zero_of_notMem_tsupport h])

theorem norm_average (c : Continuous β) (s : HasCompactSupport β) (i1 : ∫ g, β g ∂μ = 1) (i2 : ∫ g, ‖β g‖ ∂μ = 1) {T : G → E} (cT : Continuous T)
    (v) {e} (h : ∀ g, β g ≠ 0 → ‖T g - v‖ ≤ e) : ‖∫ g, β g • T g ∂μ - v‖ ≤ e := by
  have i := c.integrable_of_hasCompactSupport (μ := μ) s
  have j : Integrable (fun g => β g • T g) μ := (c.smul cT).integrable_of_hasCompactSupport s.smul_right
  rw [← one_smul ℂ v, ← i1, ← integral_smul_const, ← integral_sub j (i.smul_const v), ← one_mul e, ← i2, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (i.norm.mul_const e) (.of_forall fun g => ?_)
  by_cases z : β g = 0
  · simp [z]
  · rw [← smul_sub, norm_smul]; gcongr; exact h g z

theorem hasDerivAt_int (c : Continuous β) (s : HasCompactSupport β) {F D : ℝ → G → ℂ} (cF : Continuous (uncurry F)) (cD : Continuous (uncurry D))
    (d : ∀ h t, HasDerivAt (F · h) (D t h) t) : HasDerivAt (fun t => ∫ h, β h * F t h ∂μ) (∫ h, β h * D 0 h ∂μ) 0 := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod s).exists_bound_of_continuousOn cD.continuousOn
  have i {f : G → ℂ} (h : Continuous f) : Integrable (fun g => β g * f g) μ := (c.mul h).integrable_of_hasCompactSupport s.mul_right
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun t h => β h * D t h) (Metric.closedBall_mem_nhds 0 one_pos)
    (.of_forall fun t => (i (cF.uncurry_left t)).1) (i (cF.uncurry_left 0)) (i (cD.uncurry_left 0)).1 (.of_forall fun h t ht => ?_)
    ((c.integrable_of_hasCompactSupport s).norm.mul_const C) (.of_forall fun h t _ => (d h t).const_mul _)).2
  by_cases z : β h = 0
  · simp [z]
  · exact norm_mul_le_of_le le_rfl (hC (t, h) ⟨ht, subset_tsupport _ z⟩)
end

theorem hasDerivAt_curve {M ι : Type} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M] [Fintype ι] (X : ι → M) (l : ι → M →L[ℝ] ℝ)
    (sum : ∀ Y, ∑ b, l b Y • X b = Y) (E : ι → ℝ → Mˣ) (E0 : ∀ b, E b 0 = 1) (cE : ∀ b, Continuous (E b))
    (dE : ∀ b, HasStrictDerivAt (fun t => (E b t).1) (X b) 0) (F : Mˣ → ℂ) (D : ι → Mˣ → ℂ) (cD : ∀ b, Continuous (D b))
    (d : ∀ b u t, HasDerivAt (fun t => F (u * E b t)) (D b (u * E b t)) t) (c : ℝ → Mˣ) (c0 : c 0 = 1) {Y}
    (dc : HasDerivAt (fun t => (c t).1) Y 0) : HasDerivAt (fun t => F (c t)) (∑ b, l b Y * D b 1) 0 := by
  classical
  have (S : Finset ι) : ∃ Φ : M → Mˣ, Continuous Φ ∧ Φ 0 = 1 ∧ HasStrictFDerivAt (fun y => (Φ y).1) (∑ b ∈ S, (l b).smulRight (X b)) 0 ∧
      HasFDerivAt (fun y => F (Φ y)) (∑ b ∈ S, (l b).smulRight (D b 1)) 0 := by
    induction S using Finset.induction with
    | empty => exact ⟨fun _ => 1, continuous_const, rfl, hasStrictFDerivAt_const .., hasFDerivAt_const ..⟩
    | insert b S hb ih =>
    obtain ⟨Φ, cΦ, Φ0, d1, d2⟩ := ih
    simp only [Finset.sum_insert hb]
    refine ⟨fun y => Φ y * E b (l b y), by fun_prop, by simp [Φ0, E0], ?_, ?_⟩
    · have := dE b
      rw [← (l b).map_zero] at this
      exact (d1.mul' (this.hasStrictFDerivAt.comp 0 (l b).hasStrictFDerivAt)).congr_fderiv (by ext; simp [Φ0, E0])
    suffices h : HasFDerivAt (fun y => F (Φ y * E b (l b y)) - F (Φ y)) ((l b).smulRight (D b 1)) 0 by simpa using h.fun_add d2
    refine hasFDerivAt_iff_isLittleO_nhds_zero.2 (.trans_isBigO (.of_bound fun ε hε => ?_) ((l b).isBigO_id _))
    obtain ⟨δ, hδ, H⟩ := Metric.continuous_iff.1 (show Continuous fun x : M × ℝ => D b (Φ x.1 * E b x.2) by fun_prop) 0 ε hε
    filter_upwards [Metric.ball_mem_nhds 0 hδ, (l b).continuous.tendsto' 0 0 (map_zero _) (Metric.ball_mem_nhds 0 hδ)] with y h1 h2
    have := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := ε)
      (fun t _ => ((d b (Φ y) t).fun_sub ((hasDerivAt_id t).smul_const (D b 1))).hasDerivWithinAt)
      (fun t ht => by simpa [Φ0, E0, dist_eq_norm] using (H (y, t) (max_lt h1 ht)).le) (Metric.mem_ball_self hδ) h2
    simpa [E0, sub_right_comm] using this
  obtain ⟨Φ, -, Φ0, d1, d2⟩ := this .univ
  replace d1 := d1.congr_fderiv (g' := (ContinuousLinearEquiv.refl ℝ M : M →L[ℝ] M)) (by ext y; simpa using sum y)
  have e : (Φ 0).1 = c 0 := by rw [Φ0, c0]
  have := d2.comp_hasDerivAt_of_eq 0 (d1.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 dc e) (by
    rw [comp_apply, ← e]; exact d1.localInverse_apply_image.symm)
  refine (this.congr_deriv (by simp)).congr_of_eventuallyEq ?_
  have t := dc.continuousAt.tendsto
  rw [← e] at t
  exact (t.eventually d1.eventually_right_inverse).mono fun t h => congrArg F (Units.ext h.symm)

variable {r : ℕ}

abbrev ex (X : Matrix (Fin r) (Fin r) ℂ) (t : ℝ) : GL (Fin r) ℂ := (Matrix.isUnit_exp ((t : ℂ) • X)).unit
def gen (b : Fin r × Fin r × Bool) : Matrix (Fin r) (Fin r) ℂ := .single b.1 b.2.1 (if b.2.2 then Complex.I else 1)
def coord (b : Fin r × Fin r × Bool) : Matrix (Fin r) (Fin r) ℂ →ₗ[ℝ] ℝ :=
  (if b.2.2 then Complex.imLm else Complex.reLm) ∘ₗ Matrix.entryLinearMap ℝ ℂ b.1 b.2.1

theorem sum_coord (Y : Matrix (Fin r) (Fin r) ℂ) : ∑ b, coord b Y • gen b = Y := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single Y]
  simp [Fintype.sum_prod_type, coord, gen, ← Matrix.single_add, add_comm (_ * Complex.I)]

theorem ex_zero (X : Matrix (Fin r) (Fin r) ℂ) : ex X 0 = 1 := Units.ext (by simp)
theorem ex_add (X : Matrix (Fin r) (Fin r) ℂ) (s t) : ex X (s + t) = ex X s * ex X t := Units.ext (by
  simp only [Units.val_mul, IsUnit.unit_spec, Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _))

open scoped Matrix.Norms.Operator

theorem ex_cont (X : Matrix (Fin r) (Fin r) ℂ) : Continuous (ex X) :=
  (Units.isOpenEmbedding_val (R := Matrix (Fin r) (Fin r) ℂ)).continuous_iff.2 (NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const))

theorem hasDerivAt_conj (F : GL (Fin r) ℂ → ℂ) (D : Fin r × Fin r × Bool → GL (Fin r) ℂ → ℂ) (cD : ∀ b, Continuous (D b))
    (d : ∀ b u t, HasDerivAt (fun t => F (u * ex (gen b) t)) (D b (u * ex (gen b) t)) t) (u : GL (Fin r) ℂ) (X) :
    HasDerivAt (fun t => F (u⁻¹ * ex X t * u)) (∑ b, coord b (u⁻¹.1 * X * u.1) * D b 1) 0 := by
  have dE (X : Matrix (Fin r) (Fin r) ℂ) := (hasStrictDerivAt_exp_smul_const X (0 : ℝ)).congr_deriv (g' := X) (by simp)
  exact hasDerivAt_curve gen (fun b => (coord b).toContinuousLinearMap) sum_coord (fun b => ex (gen b)) (fun _ => ex_zero _) (fun _ => ex_cont _)
    (fun b => dE (gen b)) F D cD d (fun t => u⁻¹ * ex X t * u) (by rw [ex_zero]; group) (((dE X).hasDerivAt.const_mul u⁻¹.1).mul_const u.1)

end ArtinSoluble.X.A12.P3.SmoothApproximation
