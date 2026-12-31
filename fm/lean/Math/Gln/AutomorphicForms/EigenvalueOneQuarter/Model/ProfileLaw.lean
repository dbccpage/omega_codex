import Gln.AutomorphicForms.EigenvalueOneQuarter.Model.InvariantHeightModelPrice
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.CenteredPoint.EntropyConeModuloPrime
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Entropy
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Reduction
later_mathlib
open Filter Topology Set MeasureTheory ProbabilityTheory MetricLattice Discrete Discrete.PartitionProfile
  ValuedModule RankModule PlaceModule NumberField IsDedekindDomain Products CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

set_option linter.unusedSectionVars false
noncomputable section
namespace ProfileModel

section Law

variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {μ ν ρ : Measure ℝ}

def IsLaw (x : RealFiltration L) (μ : Measure ℝ) : Prop := ∀ a, val (x.step a) = μ.real (Ici a)

theorem tendsto_of_sq {f : ℝ → ℝ} {C : ℝ} (h0 : ∀ r, 0 ≤ f r) (h : ∀ r > 0, f r * r ^ 2 ≤ C) :
    Tendsto f atTop (𝓝 0) :=
  squeeze_zero' (.of_forall h0)
    ((eventually_gt_atTop 0).mono fun r hr => (le_div_iff₀ (by positivity)).2 (h r hr))
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))

theorem step_atTop (x : RealFiltration L) : Tendsto (fun a => val (x.step a)) atTop (𝓝 0) := by
  refine tendsto_of_sq (C := 4 * dist x 0 ^ 2) (fun _ => CompleteMetricLattice.val_nonneg _) fun r hr => ?_
  have := RealFiltration.relVal_mul_sq_le x 0 (r / 2) (half_pos hr).le
  rw [add_halves, RealFiltration.step_zero, if_neg (half_pos hr).not_ge, relVal, inf_bot_eq,
    CompleteMetricLattice.val_bot] at this
  linarith

theorem step_atBot (one : val (⊤ : L) = 1) (x : RealFiltration L) :
    Tendsto (fun a => val (x.step (-a))) atTop (𝓝 1) := by
  have := tendsto_of_sq (f := fun r => relVal ⊤ (x.step (-r))) (C := dist 0 x ^ 2)
    (fun _ => relVal_nonneg ..) fun r hr => by
      simpa [RealFiltration.step_zero] using RealFiltration.relVal_mul_sq_le 0 x (-r) hr.le
  simpa [relVal, one] using this.const_sub 1

theorem exists_law (one : val (⊤ : L) = 1) (x : RealFiltration L) :
    ∃ μ, IsProbabilityMeasure μ ∧ IsLaw x μ := by
  let F : StieltjesFunction ℝ := ⟨fun a => val (x.step (-a)),
    fun a b h => val_mono (x.antitone_step (neg_le_neg h)), fun a => continuousWithinAt_Ioi_iff_Ici.1
      ((continuous_val.tendsto _).comp ((x.tendsto_step_nhdsLT (-a)).comp tendsto_neg_nhdsGT))⟩
  have bot : Tendsto F atBot (𝓝 0) := (step_atTop x).comp tendsto_neg_atBot_atTop
  have := F.isProbabilityMeasure bot (step_atBot one x)
  refine ⟨F.measure.map Neg.neg, ⟨by rw [Measure.map_apply measurable_neg .univ]; simp⟩, fun a => ?_⟩
  rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Ici, Set.neg_preimage, Set.neg_Ici,
    F.measure_Iic bot]
  simp [F, CompleteMetricLattice.val_nonneg]

theorem IsLaw.moment (one : val (⊤ : L) = 1) [IsProbabilityMeasure μ] (h : IsLaw x μ) :
    Integrable (fun t => t ^ 2) μ ∧ ∫ t, t ^ 2 ∂μ = ‖x‖ ^ 2 := by
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ uIoc 0 p.2}
  have hS : MeasurableSet S := (measurableSet_lt (f := fun p : ℝ × ℝ => min 0 p.2) (by fun_prop)
    measurable_fst).inter (measurableSet_le (g := fun p : ℝ × ℝ => max 0 p.2) measurable_fst (by fun_prop))
  let f := S.indicator fun p => ENNReal.ofReal (2 * |p.1|)
  have inner (a : ℝ) : ∫⁻ t, f (a, t) ∂μ = .ofReal (2 * (a * layerCakeIntegrand val x.step a)) := by
    obtain ha | ha := le_or_gt a 0
    · have : (fun t => f (a, t)) = (Ici a)ᶜ.indicator fun _ => .ofReal (2 * |a|) := by
        ext t; simp [f, S, indicator, mem_uIoc, ha, ha.not_gt]
      rw [this, lintegral_indicator_const measurableSet_Ici.compl, ← ofReal_measureReal,
        ← ENNReal.ofReal_mul (by positivity), measureReal_compl measurableSet_Ici, layerCakeIntegrand,
        if_pos ha, one, h a, abs_of_nonpos ha, probReal_univ]
      congr 1; ring
    · have : (fun t => f (a, t)) = (Ici a).indicator fun _ => .ofReal (2 * |a|) := by
        ext t; simp [f, S, indicator, mem_uIoc, ha, ha.not_ge]
      rw [this, lintegral_indicator_const measurableSet_Ici, ← ofReal_measureReal,
        ← ENNReal.ofReal_mul (by positivity), layerCakeIntegrand, if_neg ha.not_ge, h a, abs_of_pos ha,
        CompleteMetricLattice.val_bot]
      congr 1; ring
  have outer (t : ℝ) : ∫⁻ a, f (a, t) = .ofReal (t ^ 2) := by
    have : (fun a => f (a, t)) = (uIoc 0 t).indicator fun a => .ofReal (2 * |a|) := rfl
    have I := integral_pow_abs_sub_uIoc (a := 0) (b := t) (n := 1)
    simp only [sub_zero, pow_one] at I
    rw [this, lintegral_indicator measurableSet_uIoc, ← ofReal_integral_eq_lintegral_ofReal
      (Continuous.integrableOn_uIoc (by fun_prop)) (.of_forall fun _ => by positivity), integral_const_mul, I]
    congr 1; norm_num; ring
  have total : ∫⁻ t, .ofReal (t ^ 2) ∂μ = .ofReal (‖x‖ ^ 2) := by
    rw [EuclideanCone.norm_def, x.dist_zero_sq_eq_integral, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (x.integrable_mul.const_mul 2)
        (.of_forall fun a => mul_nonneg zero_le_two (mul_layerCakeIntegrand_nonneg a))]
    simp only [← inner, ← outer]
    exact (lintegral_lintegral_swap (f := fun a t => f (a, t))
      (Measurable.indicator (by fun_prop) hS).aemeasurable).symm
  have nonneg : 0 ≤ᵐ[μ] fun t : ℝ => t ^ 2 := .of_forall fun t => sq_nonneg t
  refine ⟨⟨by fun_prop, (hasFiniteIntegral_iff_ofReal nonneg).2 (total ▸ ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nonneg (by fun_prop), total, ENNReal.toReal_ofReal (sq_nonneg _)]

structure IsSum {α : Type*} [Lattice α] (v : α → ℝ) (m n : ℝ → ℝ) (X Y Z : ℝ → α) : Prop where
  mono : Monotone v
  modular : ∀ S T, v (S ⊔ T) + v (S ⊓ T) = v S + v T
  bound : ∀ S, v S ∈ Icc 0 1
  anti : Antitone X
  law : ∀ a, v (X a) = m a
  indep : ∀ a b, v (X a ⊓ Y b) = m a * n b
  between : ∀ a b, Z (a + b) ∈ uIcc (X a) (Y b)

variable {α β : Type*} [Lattice α] [IsModularLattice α] [Lattice β] [IsModularLattice β] {v : α → ℝ}
  {v' : β → ℝ} {m n : ℝ → ℝ} {X Y Z : ℝ → α} {X' Y' Z' : ℝ → β}

theorem IsSum.slice (h : IsSum v m n X Y Z) {a b : ℝ} (le : a ≤ b) (c : ℝ) :
    v (X a ⊓ Z c) - v (X b ⊓ Z c) ∈ Icc ((m a - m b) * n (c - a)) ((m a - m b) * n (c - b)) := by
  have key (T) : v (X a ⊓ T) - v (X b ⊓ T) = v (X a ⊓ T ⊔ X b) - v (X b) := by
    have := h.modular (X a ⊓ T) (X b)
    rw [inf_right_comm, inf_of_le_right (h.anti le)] at this
    linarith
  have lo := (h.between a (c - a)).1
  have hi := (h.between b (c - b)).2
  rw [add_sub_cancel] at lo hi
  simp only [sub_mul, ← h.indep, key, mem_Icc, sub_le_sub_iff_right]
  refine ⟨h.mono (sup_le_sup_right (le_inf inf_le_left lo) _), h.mono (sup_le ?_ le_sup_right)⟩
  rw [inf_sup_assoc_of_le _ (h.anti le), sup_comm]
  exact inf_le_inf_left _ hi

theorem IsSum.le (h : IsSum v m n X Y Z) (h' : IsSum v' m n X' Y' Z') (top : Tendsto m atTop (𝓝 0))
    (bot : Tendsto (fun a => m (-a)) atTop (𝓝 1)) (c : ℝ) {δ : ℝ} (pos : 0 < δ) :
    v (Z c) ≤ v' (Z' (c - δ)) := by
  let f (a) := v (X a ⊓ Z c) - v' (X' a ⊓ Z' (c - δ))
  have step (a) : f a ≤ f (a + δ) := by
    have p := (h.slice (le_add_of_nonneg_right pos.le : a ≤ a + δ) c).2
    have q := (h'.slice (le_add_of_nonneg_right pos.le : a ≤ a + δ) (c - δ)).1
    rw [show c - δ - a = c - (a + δ) by ring] at q
    simp only [f]; linarith
  have far (a) (k : ℕ) : f a ≤ f (a + k * δ) := by
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (by simpa [add_mul, add_assoc] using step (a + k * δ))
  have small (a) : f a ≤ m a := by
    simp only [f]
    linarith [h.law a, h.mono (inf_le_left : X a ⊓ Z c ≤ _), (h'.bound (X' a ⊓ Z' (c - δ))).1]
  have nonpos (a) : f a ≤ 0 := ge_of_tendsto' (top.comp (tendsto_atTop_add_const_left _ a
    (tendsto_natCast_atTop_atTop.atTop_mul_const pos))) fun k => (far a k).trans (small _)
  have : 1 ≤ 1 + v' (Z' (c - δ)) - v (Z c) := le_of_tendsto' bot fun a => by
    have := nonpos (-a)
    simp only [f] at this
    linarith [h.modular (X (-a)) (Z c), h.law (-a), (h.bound (X (-a) ⊔ Z c)).2,
      h'.mono (inf_le_right : X' (-a) ⊓ Z' (c - δ) ≤ _)]
  linarith

theorem le_of_shift [IsFiniteMeasure μ] {r c : ℝ} (h : ∀ δ > 0, r ≤ μ.real (Ici (c - δ))) :
    r ≤ μ.real (Ici c) := by
  have lim := tendsto_measure_biInter_gt (μ := μ) (s := fun δ : ℝ => Ici (c - δ)) (a := 0)
    (fun _ _ => nullMeasurableSet_Ici) (fun i j _ le => Ici_subset_Ici.2 (by linarith))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have : ⋂ δ > (0 : ℝ), Ici (c - δ) = Ici c := by
    ext t; simpa using le_iff_forall_pos_le_add.symm
  rw [this] at lim
  exact ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim)
    (eventually_nhdsWithin_of_forall h)

theorem IsLaw.eq_conv (one : val (⊤ : L) = 1) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (hx : IsLaw x μ) (hy : IsLaw y ν) (hz : IsLaw (x ∔ y) ρ)
    (indep : ∀ a b, val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b)) : ρ = μ ∗ ν := by
  have A : IsSum val (val <| x.step ·) (val <| y.step ·) x.step y.step (x ∔ y).step :=
    ⟨val_mono, val_sup_add_val_inf, fun S => ⟨CompleteMetricLattice.val_nonneg S, one ▸ val_mono le_top⟩,
      x.antitone_step, fun _ => rfl, indep, x.step_coneAdd_mem_uIcc y⟩
  have B : IsSum (α := Subtype (MeasurableSet (α := ℝ × ℝ))) (fun S => (μ.prod ν).real S.1)
      (val <| x.step ·) (val <| y.step ·) (fun a => ⟨_, measurable_fst (measurableSet_Ici (a := a))⟩)
      (fun a => ⟨_, measurable_snd (measurableSet_Ici (a := a))⟩)
      (fun a => ⟨_, measurable_add (measurableSet_Ici (a := a))⟩) :=
    ⟨fun _ _ h => measureReal_mono h, fun S T => measureReal_union_add_inter T.2,
      fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩, fun a b le p hp => le.trans hp,
      fun a => by simp only [← prod_univ, measureReal_prod_prod, hx a, probReal_univ, mul_one],
      fun a b => by rw [hx a, hy b]; exact measureReal_prod_prod (Ici a) (Ici b),
      fun a b => ⟨fun p hp => add_le_add (α := ℝ) hp.1 hp.2, fun p hp => le_or_le_of_add_le_add (α := ℝ) hp⟩⟩
  have conv (c) : (μ ∗ ν).real (Ici c) = (μ.prod ν).real ((fun p => p.1 + p.2) ⁻¹' Ici c) :=
    map_measureReal_apply measurable_add measurableSet_Ici
  refine Measure.ext_of_Ici _ _ fun c => (measureReal_eq_measureReal_iff).1 <|
    le_antisymm (le_of_shift fun δ pos => ?_) (le_of_shift fun δ pos => ?_) <;> rw [conv, ← hz]
  exacts [A.le B (step_atTop x) (step_atBot one x) c pos, B.le A (step_atTop x) (step_atBot one x) c pos]

theorem gaussian_of_stable [IsProbabilityMeasure μ] (sq : Integrable (fun t => t ^ 2) μ)
    (stable : μ = μ.map ((√2)⁻¹ * ·) ∗ μ.map ((√2)⁻¹ * ·)) :
    μ = gaussianReal 0 (∫ t, t ^ 2 ∂μ).toNNReal := by
  have : IsProbabilityMeasure (μ.map ((√2)⁻¹ * ·)) := ⟨by rw [Measure.map_apply (by fun_prop) .univ]; simp⟩
  have int : Integrable (fun t => t) μ :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 sq).integrable one_le_two
  have int' : Integrable (fun t => t) (μ.map ((√2)⁻¹ * ·)) :=
    (integrable_map_measure (by fun_prop) (by fun_prop)).2 (int.const_mul _)
  have mean : ∫ t, t ∂μ = 0 := by
    have h := integral_conv (stable ▸ int)
    have m : ∫ t, t ∂μ.map ((√2)⁻¹ * ·) = (√2)⁻¹ * ∫ t, t ∂μ := by
      rw [integral_map (by fun_prop) (by fun_prop), integral_const_mul]
    simp only [← stable, integral_add (integrable_const _) int', integral_const, probReal_univ, one_smul,
      integral_add int' (integrable_const _), m] at h
    have lt : (2 : ℝ)⁻¹ < (√2)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith [Real.sqrt_two_lt_three_halves])
    nlinarith
  have power (k : ℕ) (t : ℝ) : charFun μ ((√(2 ^ k : ℕ))⁻¹ * t) ^ 2 ^ k = charFun μ t := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := congrArg (charFun · ((√(2 ^ k : ℕ))⁻¹ * t)) stable
      simp only [charFun_conv, charFun_map_mul] at h
      rw [← ih, h, ← pow_two, ← pow_mul, pow_succ']
      congr 2; push_cast; rw [Real.sqrt_mul zero_le_two]; ring
  have nonneg : 0 ≤ ∫ t, t ^ 2 ∂μ := integral_nonneg fun t => sq_nonneg t
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gaussianReal, Real.coe_toNNReal _ nonneg]
  obtain zero | pos := nonneg.eq_or_lt
  · have ae := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg t) sq).1 zero.symm
    rw [← zero, charFun_apply, integral_congr_ae (g := fun _ => 1) (ae.mono fun a ha => by simp [show a = 0 by simpa using ha])]
    simp
  set V := ∫ t, t ^ 2 ∂μ with hV
  have lim := (tendsto_charFun_inv_sqrt_mul_pow (P := μ) (X := ((√V)⁻¹ * ·)) (by fun_prop)
    (by rw [integral_const_mul, mean, mul_zero])
    (by simp [mul_pow, integral_const_mul, ← hV, nonneg, pos.ne']) (√V * t)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ)))
  have cancel (r : ℝ) : (√V)⁻¹ * (r * (√V * t)) = r * t := by field_simp
  simp only [Function.comp_def, charFun_map_mul, cancel, power, tendsto_const_nhds_iff] at lim
  rw [lim, ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt nonneg]
  congr 1; push_cast; ring

end Law

section Profile

variable {K : Type} [Field K]

theorem dim_cross_unit {M : RankModule K} (S T : M.Sub Unit) : dim (cross S T) = dim (S ⊓ T) := by
  have : cross S T = (S ⊓ T).pow (Unit × Unit) := by
    ext x; simp [cross, Unique.forall_iff]
  simp [this, dim_pow]

theorem inner_add (G : GaussianModel K) (η ξ ζ) :
    ⟪G.filtration (ofCoeffs η), G.filtration (ofCoeffs (ξ + ζ))⟫ =
      ⟪G.filtration (ofCoeffs η), G.filtration (ofCoeffs ξ)⟫ +
        ⟪G.filtration (ofCoeffs η), G.filtration (ofCoeffs ζ)⟫ := by
  rw [G.filtration_ofCoeffs_add]
  exact Splits.inner_left_coneAdd (G.isOpposite_ofCoeffs η) (G.splits_ofCoeffs ..) (G.splits_ofCoeffs ..)

theorem isLaw_gaussian (G : GaussianModel K) (h : DimensionsMultiply G.action) (x) :
    IsLaw (G.filtration x) (gaussianReal 0 (‖G.filtration x‖ ^ 2).toNNReal) := by
  have one := G.M.val_top_unit
  obtain ⟨μ, _, hμ⟩ := exists_law one (G.filtration x)
  obtain ⟨sq, var⟩ := hμ.moment one
  rwa [← var, ← gaussian_of_stable sq]
  let c : ℝ≥0 := (NNReal.sqrt 2)⁻¹
  have unit : c ^ 2 + c ^ 2 = 1 := by simp [c]; norm_num
  have : IsProbabilityMeasure (μ.map ((√2)⁻¹ * ·)) := ⟨by rw [Measure.map_apply (by fun_prop) .univ]; simp⟩
  have moved (g : Symmetry) {y : G.M.Filtration} {ν} (hy : IsLaw y ν) : IsLaw (g • y) ν :=
    fun a => ((G.action g).dim_app _).trans (hy a)
  have scaled : IsLaw (G.filtration (c • x)) (μ.map ((√2)⁻¹ * ·)) := fun a => by
    rw [G.filtration_nnreal_smul, RealFiltration.step_smul (by simp [c]), hμ,
      map_measureReal_apply (by fun_prop) measurableSet_Ici, preimage_const_mul_Ici₀ _ (by positivity)]
    simp [c]
  refine IsLaw.eq_conv one (moved (.copy 0) scaled) (moved (.copy 1) scaled) ?_ fun a b => ?_
  · rw [← G.filtration_rotate fun _ => c, ← GaussianModel.rotation_smul_filtration unit]
    exact moved _ hμ
  · exact (dim_cross_unit _ _).symm.trans ((h _ _).trans
      (congrArg₂ _ ((G.action _).dim_app _).symm ((G.action _).dim_app _).symm))

variable [NumberField K] (A : AdelicModel K)

theorem norm_block (I : Finset Site) : ‖A.filtration (block 1 I)‖ ^ 2 = ∑ n ∈ I, Real.log n.1 := by
  obtain ⟨v, -⟩ := ResiduePoint.exists_p_eq K Nat.prime_two
  have same (x) : ‖(A.fibre v).filtration x‖ = ‖A.filtration x‖ := (A.reductionAt v).norm_mapFiltration _
  have : (A.fibre v).IsModP v.p := { norm_sq_eq := by rw [same, A.isVarianceNormalized.norm_sq_eq] }
  have h := (uniform_pattern I).norm_info_sq (X := (A.fibre v).M.Filtration)
  rw [ModP.info_pattern] at h
  rw [← same]
  refine h.trans ?_
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (by simp), ← Finset.sum_coe_sort I]
  simp

theorem norm_sq (g : LocalPerm) (ξ) : ‖A.filtration (g • ofCoeffs ξ)‖ ^ 2 = siteVariance ξ := by
  let F (ξ) := A.filtration (ofCoeffs ξ)
  have zero : F 0 = 0 := A.toGaussianModel.filtration_zero
  have add (η ξ ζ) : ⟪F η, F (ξ + ζ)⟫ = ⟪F η, F ξ⟫ + ⟪F η, F ζ⟫ := inner_add ..
  have pos (η ξ) (c : ℝ≥0) : ⟪F η, F ((c : ℝ) • ξ)⟫ = c * ⟪F η, F ξ⟫ := by
    simp only [F, ← NNReal.smul_def, ofCoeffs_smul, A.filtration_nnreal_smul, EuclideanCone.inner_smul_right]
  have smul (η ξ) (c : ℝ) : ⟪F η, F (c • ξ)⟫ = c * ⟪F η, F ξ⟫ := by
    obtain h | h := le_total 0 c
    · exact pos η ξ ⟨c, h⟩
    · have p : ⟪F η, F (-c • ξ)⟫ = -c * _ := pos η ξ ⟨-c, neg_nonneg.2 h⟩
      have := add η (c • ξ) (-c • ξ)
      rw [← add_smul, add_neg_cancel, _root_.zero_smul, zero, EuclideanCone.inner_zero_right] at this
      linarith
  have diag (n : Site) : ‖F (.single n 1)‖ ^ 2 = Real.log n.1 := by
    simpa [block, Finsupp.indicator_singleton] using norm_block A {n}
  have off {n m : Site} (ne : m ≠ n) : ⟪F (.single n 1), F (.single m 1)⟫ = 0 := by
    have h := norm_block A {n, m}
    have : Finsupp.indicator {n, m} (fun _ _ => (1 : ℝ)) = .single n 1 + .single m 1 := by
      ext k; grind [Finsupp.add_apply, Finsupp.indicator_apply]
    rw [block, this, A.filtration_ofCoeffs_add, norm_coneAdd_sq, Finset.sum_pair ne.symm] at h
    linarith [diag n, diag m]
  have single (n : Site) (ξ) : ⟪F (.single n 1), F ξ⟫ = ξ n * Real.log n.1 := by
    induction ξ using Finsupp.induction_linear with
    | zero => simp [zero]
    | add ξ ζ p q => simp [add, p, q, add_mul]
    | single m c =>
      rw [← Finsupp.smul_single_one m c, smul]
      obtain rfl | ne := eq_or_ne m n
      · simp [EuclideanCone.inner_self, diag]
      · simp [off ne, ne]
  have sum := map_finsuppSum (AddMonoidHom.mk' (fun ζ => ⟪F ξ, F ζ⟫) (add ξ)) ξ Finsupp.single
  rw [Finsupp.sum_single] at sum
  rw [← GaussianModel.smul_filtration, norm_group_smul, ← EuclideanCone.inner_self]
  refine sum.trans (Finsupp.sum_congr fun n _ => ?_)
  rw [AddMonoidHom.mk'_apply, ← Finsupp.smul_single_one, smul, EuclideanCone.inner_comm, single]
  ring

theorem dim_step (h : DimensionsMultiply A.action) (g : LocalPerm) (ξ) (a : ℝ) :
    dim ((A.filtration (g • ofCoeffs ξ)).step a) = (gaussianReal 0 (siteVariance ξ).toNNReal).real (Ici a) :=
  norm_sq A g ξ ▸ isLaw_gaussian _ h _ a

end Profile

section Lim

variable {R I J ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] {R' : J → Type} [∀ j, CommRing (R' j)]

structure Lim (σ : ∀ j, R →+* R' j) (M : ∀ j, ValuedModule (R' j)) (U : Ultrafilter I)
    (s : I → (J → ℝ) →ₗ[ℝ] ℝ) (N : ValuedModule R) where
  Rep : ∀ {ι : Type} [Fintype ι], (∀ j, (M j).Sub ι) → N.Sub ι → Prop
  mapSup : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {X S Y T}, Rep X S → ∀ t : Matrix κ ι R, Rep Y T →
    Rep (fun j => (X j).mapSup (t.map (σ j)) (Y j)) (S.mapSup t T)
  infComap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {X S Y T}, Rep X S → ∀ t : Matrix κ ι R, Rep Y T →
    Rep (fun j => (X j).infComap (t.map (σ j)) (Y j)) (S.infComap t T)
  hom : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {X S Y T} {t : Matrix κ ι R}, Rep X S → Rep Y T →
    (∀ j, t.map (σ j) ∈ (X j).hom (Y j)) → t ∈ S.hom T
  pi : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {μ : κ → Type} [∀ k, Fintype (μ k)] (e : (Σ k, μ k) ≃ ι)
    {X : ∀ k j, (M j).Sub (μ k)} {S : ∀ k, N.Sub (μ k)}, (∀ k, Rep (X k) (S k)) →
    Rep (fun j => Sub.pi e (X · j)) (Sub.pi e S)
  tendsto : ∀ {ι : Type} [Fintype ι] {X} {S : N.Sub ι}, Rep X S →
    Tendsto (fun i => s i fun j => val (X j)) U (𝓝 (val S))
  dense : ∀ (ι : Type) [Fintype ι], Dense {S : N.Sub ι | ∃ X, Rep X S}

variable {σ : ∀ j, R →+* R' j} {M : ∀ j, ValuedModule (R' j)} {U : Ultrafilter I}
  {s : I → (J → ℝ) →ₗ[ℝ] ℝ} {N : ValuedModule R}

variable (σ M U s) in
theorem exists_lim (mono : ∀ i, Monotone (s i)) (ok : ∀ {ι : Type} [Fintype ι], (∀ j, (M j).Sub ι) → Prop)
    (ne : ∀ (ι : Type) [Fintype ι], ∃ X, ok (ι := ι) X)
    (ops : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {X Y}, ok X → ok Y →
      ok (fun j => (X j).mapSup (t.map (σ j)) (Y j)) ∧ ok (fun j => (X j).infComap (t.map (σ j)) (Y j)))
    (bdd : ∀ {ι : Type} [Fintype ι] {X}, ok (ι := ι) X → ∃ a b, ∀ i, s i (fun j => val (X j)) ∈ Icc a b) :
    ∃ (N : ValuedModule R) (_ : ∀ ι [Fintype ι], CompleteSpace (N.Sub ι)) (D : Lim σ M U s N),
      ∀ {ι : Type} [Fintype ι] (X), (∃ S : N.Sub ι, D.Rep X S) ↔ ok X := by
  have lim (ι : Type) [Fintype ι] (X : {X // ok (ι := ι) X}) :
      ∃ r, Tendsto (fun i => s i fun j => val (X.1 j)) U (𝓝 r) := by
    obtain ⟨a, b, h⟩ := bdd X.2
    obtain ⟨r, -, hr⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun i => s i fun j => val (X.1 j))
      (tendsto_principal.2 (.of_forall h))
    exact ⟨r, hr⟩
  choose v hv using lim
  let C : Premodule R :=
    { Obj ι _ := {X // ok (ι := ι) X}
      hom X Y :=
        { carrier := {t | ∀ j, t.map (σ j) ∈ (X.1 j).hom (Y.1 j)}
          add_mem' p q j := by simpa [Matrix.map_add] using add_mem (p j) (q j)
          zero_mem' j := by simp
          smul_mem' c t p j := by
            convert Submodule.smul_mem _ (σ j c) (p j) using 1
            ext; simp }
      mapSup X t Y := ⟨_, (ops t X.2 Y.2).1⟩
      infComap X t Y := ⟨_, (ops t X.2 Y.2).2⟩
      val X := v _ X
      nonempty ι _ := nonempty_subtype.2 (ne ι)
      one_mem X j := by simp [Sub.one_mem_hom_iff_le]
      mul_mem p q j := by simpa using Sub.mul_mem_hom (p j) (q j)
      mem_mapSup := by simp [Sub.mem_mapSup_hom, forall_and]
      mem_infComap := by simp [Sub.mem_hom_infComap_iff, forall_and]
      val_mono h := le_of_tendsto_of_tendsto' (hv _ _) (hv _ _) fun i => mono i fun j =>
        val_mono (by simpa [Sub.one_mem_hom_iff_le] using h j)
      modular X t Y := tendsto_nhds_unique ((hv _ _).add (hv _ _)) <| ((hv _ X).add (hv _ Y)).congr fun i => by
        simp only [← map_add]
        exact congrArg _ (funext fun j => (val_mapSup_add_val_infComap ..).symm) }
  refine ⟨C.completion, fun _ _ => inferInstance,
    ⟨fun X S => ∃ A : C.Obj _, A.1 = X ∧ C.toSub A = S, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun X => ?_⟩
  · rintro ι κ _ _ _ _ _ _ ⟨A, rfl, rfl⟩ t ⟨B, rfl, rfl⟩
    exact ⟨C.mapSup A t B, rfl, C.toSub_mapSup ..⟩
  · rintro ι κ _ _ _ _ _ _ ⟨A, rfl, rfl⟩ t ⟨B, rfl, rfl⟩
    exact ⟨C.infComap A t B, rfl, C.toSub_infComap ..⟩
  · rintro ι κ _ _ _ _ _ _ t ⟨A, rfl, rfl⟩ ⟨B, rfl, rfl⟩ h
    exact C.mem_toSub_hom h
  · classical
    intro ι κ _ _ μ _ e X S h
    choose A hX hS using h
    obtain rfl := funext hX
    obtain rfl := funext hS
    have prod (j) := Sub.eq_pi_iff.1 (refl (Sub.pi e fun k => (A k).1 j))
    obtain ⟨P, hP⟩ := C.exists_factorization_of_mul_mem_hom (A := A)
      (i := fun k => (1 : Matrix ι ι R).submatrix id (e ∘ .mk k))
      (p := fun k => Matrix.selectionMatrix R (e ∘ .mk k)) fun k l j => by
        simpa [← Matrix.submatrix_map, Matrix.selectionMatrix_map] using
          Sub.mul_mem_hom (prod j l).2 (prod j k).1
    refine ⟨P, funext fun j => Sub.eq_pi_iff.2 fun k => ?_,
      Sub.eq_pi_iff.2 fun k => (hP k).imp C.mem_toSub_hom C.mem_toSub_hom⟩
    simpa [← Matrix.submatrix_map, Matrix.selectionMatrix_map] using And.intro ((hP k).1 j) ((hP k).2 j)
  · rintro ι _ _ _ ⟨A, rfl, rfl⟩
    rw [C.val_toSub]; exact hv _ A
  · exact fun ι _ => (C.denseRange_toSub ι).mono (range_subset_iff.2 fun A => ⟨_, A, rfl, rfl⟩)
  · exact ⟨fun ⟨_, A, h, _⟩ => h ▸ A.2, fun h => ⟨_, ⟨X, h⟩, rfl, rfl⟩⟩

namespace Lim

variable (D : Lim σ M U s N) {X Y Z : ∀ j, (M j).Sub ι} {S T V : N.Sub ι}

theorem congr (h : D.Rep X S) (eq : ∀ j, X j = Y j) : D.Rep Y S := funext eq ▸ h

theorem le (h : D.Rep X S) (h' : D.Rep Y T) (le : ∀ j, X j ≤ Y j) : S ≤ T := by
  classical exact Sub.one_mem_hom_iff_le.1 (D.hom h h' (by simpa [Sub.one_mem_hom_iff_le]))

theorem eq (h : D.Rep X S) (h' : D.Rep Y T) (eq : ∀ j, X j = Y j) : S = T :=
  (D.le h h' (eq · |>.le)).antisymm (D.le h' h (eq · |>.ge))

theorem sup (h : D.Rep X S) (h' : D.Rep Y T) : D.Rep (fun j => X j ⊔ Y j) (S ⊔ T) := by
  classical simpa using D.mapSup h 1 h'

theorem inf (h : D.Rep X S) (h' : D.Rep Y T) : D.Rep (fun j => X j ⊓ Y j) (S ⊓ T) := by
  classical simpa using D.infComap h 1 h'

theorem uIcc (hV : D.Rep Z V) (h : D.Rep X S) (h' : D.Rep Y T) (m : ∀ j, Z j ∈ uIcc (X j) (Y j)) :
    V ∈ uIcc S T := ⟨D.le (D.inf h h') hV (m · |>.1), D.le hV (D.sup h h') (m · |>.2)⟩

theorem cross {Y} {T : N.Sub κ} (h : D.Rep X S) (h' : D.Rep Y T) :
    D.Rep (fun j => cross (X j) (Y j)) (cross S T) := D.inf (D.pi _ fun _ => h) (D.pi _ fun _ => h')

theorem directSum {Y} {T : N.Sub κ} (h : D.Rep X S) (h' : D.Rep Y T) :
    D.Rep (fun j => (X j).directSum (Y j)) (S.directSum T) := by
  unfold Sub.directSum
  apply D.pi
  rintro (_ | _)
  exacts [h, h']

theorem val_eq (h : D.Rep X S) {r : ℝ} (eq : ∀ i, s i (fun j => val (X j)) = r) : val S = r :=
  tendsto_nhds_unique (D.tendsto h) (by simp [eq])

@[elab_as_elim] theorem ind {p : N.Sub ι → Prop} (S) (closed : IsClosed {S | p S})
    (h : ∀ X S, D.Rep X S → p S) : p S :=
  closure_minimal (s := {S | ∃ X, D.Rep X S}) (fun S ⟨X, r⟩ => h X S r) closed (D.dense ι S)

theorem exists_reduction {O Q : Type} [CommRing O] [CommRing Q] [Algebra O R] (τ : O →+* Q)
    {N' : ValuedModule Q} [∀ ι [Fintype ι], CompleteSpace (N'.Sub ι)]
    (Rel : ∀ {ι : Type} [Fintype ι], (∀ j, (M j).Sub ι) → N'.Sub ι → Prop)
    (total : ∀ {ι : Type} [Fintype ι] {X} {S : N.Sub ι}, D.Rep X S → ∃ S', Rel X S')
    (lax : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {X S Y T} (t : Matrix κ ι O), Rel X S → Rel Y T →
      (∀ j, (t.map (algebraMap O R)).map (σ j) ∈ (X j).hom (Y j)) → t.map τ ∈ S.hom T)
    (vals : ∀ {ι : Type} [Fintype ι] {X Y} {S T : N.Sub ι} {S' T'}, D.Rep X S → D.Rep Y T → Rel X S' →
      Rel Y T' → val S' - val T' = val S - val T) :
    ∃ r : N.Reduction τ N', ∀ {ι : Type} [Fintype ι] {X} {S : N.Sub ι}, D.Rep X S → Rel X (r.app S) := by
  classical
  have mono {ι : Type} [Fintype ι] {X Y} {S T : N'.Sub ι} (h : Rel X S) (h' : Rel Y T)
      (le : ∀ j, X j ≤ Y j) : S ≤ T := by
    simpa [Sub.one_mem_hom_iff_le] using lax 1 h h' (by simpa [Sub.one_mem_hom_iff_le, -Matrix.map_map])
  have ext (ι : Type) [Fintype ι] :
      ∃ f : N.Sub ι → N'.Sub ι, Continuous f ∧ ∀ {X S}, D.Rep X S → Rel X (f S) := by
    choose b hb using fun p : {p : _ × N.Sub ι // D.Rep p.1 p.2} => total p.2
    obtain ⟨f, lip, hf⟩ := DenseRange.exists_lipschitzWith_extension (a := fun p => p.1.2) (b := b) (C := 1)
      ((D.dense ι).mono (by rintro S ⟨X, h⟩; exact ⟨⟨(X, S), h⟩, rfl⟩)) fun p q => by
        obtain ⟨m, hm⟩ := total (D.inf p.2 q.2)
        simp only [dist_eq_val_add_sub, NNReal.coe_one]
        linarith [vals p.2 (D.inf p.2 q.2) (hb p) hm, vals q.2 (D.inf p.2 q.2) (hb q) hm, val_mono
          (le_inf (mono hm (hb p) fun _ => inf_le_left) (mono hm (hb q) fun _ => inf_le_right))]
    exact ⟨f, lip.continuous, fun {X S} h => (hf ⟨(X, S), h⟩).symm ▸ hb ⟨(X, S), h⟩⟩
  choose f cont hf using ext
  refine ⟨⟨f _, .of_le_infComap fun S t T => ?_, fun S T => ?_⟩, hf _⟩
  · refine D.ind S (isClosed_le (by fun_prop) (by fun_prop)) fun X S hS => ?_
    refine D.ind T (isClosed_le (by fun_prop) (by fun_prop)) fun Y T hT => ?_
    have h := hf _ (D.infComap hS (t.map (algebraMap O R)) hT)
    exact Sub.le_infComap_iff.2 ⟨mono h (hf _ hS) fun _ => Sub.infComap_le_left ..,
      lax t h (hf _ hT) fun _ => Sub.mem_hom_infComap _ _ _⟩
  · refine D.ind S (isClosed_eq (by fun_prop) (by fun_prop)) fun X S hS => ?_
    refine D.ind T (isClosed_eq (by fun_prop) (by fun_prop)) fun Y T hT => ?_
    exact vals hS hT (hf _ hS) (hf _ hT)

theorem exists_action [∀ ι [Fintype ι], CompleteSpace (N.Sub ι)] {G : Type} [Monoid G]
    (a : ∀ j, (M j).Action G) (keeps : ∀ g {ι : Type} [Fintype ι] {X} {S : N.Sub ι}, D.Rep X S →
      ∃ T, D.Rep (fun j => (a j g).app (X j)) T) :
    ∃ b : N.Action G, ∀ g {ι : Type} [Fintype ι] {X} {S : N.Sub ι}, D.Rep X S →
      D.Rep (fun j => (a j g).app (X j)) ((b g).app S) := by
  have one (g) : ∃ φ : N.Hom N, ∀ {ι : Type} [Fintype ι] {X} {S : N.Sub ι}, D.Rep X S →
      D.Rep (fun j => (a j g).app (X j)) (φ.app S) := by
    obtain ⟨r, hr⟩ := D.exists_reduction (.id R) (fun X T => D.Rep (fun j => (a j g).app (X j)) T) (keeps g)
      (fun t h h' m => D.hom h h' fun j => (a j g).isLax.mem_hom _ (m j)) fun hS hT hS' hT' =>
        tendsto_nhds_unique ((D.tendsto hS').sub (D.tendsto hT')) <|
          ((D.tendsto hS).sub (D.tendsto hT)).congr fun i => by
            simp only [← map_sub]
            exact congrArg _ (funext fun j => ((a j g).val_sub ..).symm)
    refine ⟨⟨r, fun S t T => ?_⟩, hr⟩
    refine D.ind S (isClosed_eq (by fun_prop) (by fun_prop)) fun X S hS => ?_
    refine D.ind T (isClosed_eq (by fun_prop) (by fun_prop)) fun Y T hT => ?_
    exact D.eq (hr (D.infComap hS t hT)) (D.infComap (hr hS) t (hr hT)) fun j => Hom.app_infComap ..
  choose b hb using one
  refine ⟨⟨⟨b, Hom.ext fun ι _ S => ?_⟩, fun g h => Hom.ext fun ι _ S => ?_⟩, hb⟩ <;>
    refine D.ind S (isClosed_eq (by fun_prop) (by fun_prop)) fun X S hS => ?_
  exacts [D.eq (hb 1 hS) hS (by simp), D.eq (hb _ hS) (hb g (hb h hS)) (by simp)]

end Lim

def Bounded (P : ∀ j, PlaceModule (R' j)) (e : J → ℕ) (X : ∀ j, (P j).Sub ι) : Prop :=
  ∃ a b : ℝ, ∀ j, X j ∈ Icc ((P j).ball (e j * a) ι) ((P j).ball (e j * b) ι)

variable (σ U s) in
theorem exists_place (P : ∀ j, PlaceModule (R' j)) (e : J → ℕ) (mono : ∀ i, Monotone (s i))
    (unit : ∀ i, s i (e ·) = 1) : ∃ (Q : PlaceModule R) (D : Lim σ (P · |>.toValuedModule) U s Q.toValuedModule),
      (∀ {ι : Type} [Fintype ι] (X), (∃ S : Q.Sub ι, D.Rep X S) ↔ Bounded P e X) ∧
      (∀ (r : ℝ) (ι : Type) [Fintype ι], D.Rep (fun j => (P j).ball (e j * r) ι) (Q.ball r ι)) ∧
      ∀ (r : ℝ) {ι : Type} [Fintype ι] {X} {S : Q.Sub ι}, D.Rep X S →
        D.Rep (fun j => twist (e j * r) (X j)) (twist r S) := by
  have balls (i) (r : ℝ) (ι : Type) [Fintype ι] :
      s i (fun j => val ((P j).ball (e j * r) ι)) = -(r * Fintype.card ι) := by
    rw [← mul_one (-_), ← unit i, ← smul_eq_mul (-_), ← map_smul]
    congr 1; ext j; simp [val_ball]; ring
  have anti {ι : Type} [Fintype ι] (j) {a b : ℝ} (le : a ≤ b) :
      (P j).ball (e j * b) ι ≤ (P j).ball (e j * a) ι := ball_antitone (by gcongr)
  obtain ⟨N, _, D, ok⟩ := exists_lim σ (P · |>.toValuedModule) U s mono (Bounded P e)
    (fun ι _ => ⟨_, 0, 0, fun j => left_mem_Icc.2 le_rfl⟩)
    (fun t X Y ⟨a, b, h⟩ ⟨a', b', h'⟩ =>
      ⟨⟨a', min b b', fun j => ⟨(h' j).1.trans (Sub.right_le_mapSup ..), Sub.mapSup_le_iff.2
        ⟨Sub.hom_mono (h j).2 (anti j inf_le_left) (mem_ball_hom_ball _ _), (h' j).2.trans (anti j inf_le_right)⟩⟩⟩,
      max a a', b, fun j => ⟨ball_le_infComap _ ((anti j le_sup_left).trans (h j).1)
        ((anti j le_sup_right).trans (h' j).1), (Sub.infComap_le_left ..).trans (h j).2⟩⟩)
    fun {ι} _ X ⟨a, b, h⟩ => ⟨_, _, fun i => ⟨(balls i a ι).ge.trans (mono i fun j => val_mono (h j).1),
      (mono i fun j => val_mono (h j).2).trans (balls i b ι).le⟩⟩
  obtain ⟨o, ho⟩ := (ok fun j => (P j).base).2 ⟨0, 0, by simp [ball]⟩
  obtain ⟨π, hπ⟩ := D.exists_action
    (fun j => (P j).uniformizer.comp (AddMonoidHom.mulLeft (e j : ℝ)).toMultiplicative) fun r ι _ X S h => by
      obtain ⟨a, b, h⟩ := (ok X).1 ⟨S, h⟩
      refine (ok _).2 ⟨r.toAdd + a, r.toAdd + b, fun j => ?_⟩
      simp only [mul_add, ← twist_ball]
      exact ((P j).twistHom _).isLax.monotone.mapsTo_Icc (h j)
  have ball (r : ℝ) (ι : Type) [Fintype ι] :
      D.Rep (fun j => (P j).ball (e j * r) ι) ((π (.ofAdd r)).app (o.pow ι)) := hπ (.ofAdd r) (D.pi _ fun _ => ho)
  refine ⟨{ toValuedModule := N, base := o, uniformizer := π, uniformizer_le := fun r hr ι _ S => ?_
            val_base_pow := fun r ι _ => D.val_eq (ball r ι) (balls · r ι) }, D, ok, ball, fun r => hπ (.ofAdd r)⟩
  refine D.ind S (isClosed_le (by fun_prop) (by fun_prop)) fun X S h => ?_
  exact D.le (hπ _ h) h fun j => (P j).uniformizer_le (e j * r) (by positivity) _

end Lim

local notation "Prime" K:max => HeightOneSpectrum (𝓞 K)
local notation "w" => HeightOneSpectrum.normalizedLogNorm
local notation "int" => RingOfIntegers.mapRingHom

section Syntax

variable {K F H ι κ : Type} [Field K] [Field F] [Field H] [Fintype ι] [Fintype κ] (σ : K →+* F) (τ : F →+* H)

inductive Formula (K : Type) : (ι : Type) → [Fintype ι] → Type 1
  | box {ι : Type} [Fintype ι] : (ι → PartitionProfile × ℝ) → Formula K ι
  | directSum {ι κ : Type} [Fintype ι] [Fintype κ] : Formula K ι → Formula K κ → Formula K (ι ⊕ κ)
  | mapSup {ι κ : Type} [Fintype ι] [Fintype κ] : Formula K ι → Matrix κ ι K → Formula K κ → Formula K κ
  | infComap {ι κ : Type} [Fintype ι] [Fintype κ] : Formula K ι → Matrix κ ι K → Formula K κ → Formula K ι

namespace Formula

@[simp] def eval (G : GaussianModel K) : {ι : Type} → {_ : Fintype ι} → Formula K ι → G.M.Sub ι
  | _, _, @box _ _ _ p => Sub.box (G.step <| p ·)
  | _, _, @directSum _ _ _ _ _ a b => (eval G a).directSum (eval G b)
  | _, _, @mapSup _ _ _ _ _ a t b => (eval G a).mapSup t (eval G b)
  | _, _, @infComap _ _ _ _ _ a t b => (eval G a).infComap t (eval G b)

@[simp] def map : {ι : Type} → {_ : Fintype ι} → Formula K ι → Formula F ι
  | _, _, @box _ _ _ p => box p
  | _, _, @directSum _ _ _ _ _ a b => (map a).directSum (map b)
  | _, _, @mapSup _ _ _ _ _ a t b => (map a).mapSup (t.map σ) (map b)
  | _, _, @infComap _ _ _ _ _ a t b => (map a).infComap (t.map σ) (map b)

@[simp] def move (g : Symmetry) : {ι : Type} → {_ : Fintype ι} → Formula K ι → Formula K ι
  | _, _, @box _ _ _ p => box fun i => (g • (p i).1, (p i).2)
  | _, _, @directSum _ _ _ _ _ a b => (move g a).directSum (move g b)
  | _, _, @mapSup _ _ _ _ _ a t b => (move g a).mapSup t (move g b)
  | _, _, @infComap _ _ _ _ _ a t b => (move g a).infComap t (move g b)

def bot : Formula K ι := box fun _ => (0, -1)

def top : Formula K ι := box fun _ => (0, 0)

variable (G : GaussianModel K) (φ : Formula K ι)

@[simp] theorem map_bot : (bot : Formula K ι).map σ = bot := by simp [bot]

@[simp] theorem map_top : (top : Formula K ι).map σ = top := by simp [top]

@[simp] theorem eval_bot : (bot : Formula K ι).eval G = ⊥ := by
  simp [bot, GaussianModel.step, G.filtration_zero, RealFiltration.step_zero, one_pos.not_ge]
  exact Sub.bot_pow

@[simp] theorem eval_top : (top : Formula K ι).eval G = ⊤ := by
  simp [top, GaussianModel.step, G.filtration_zero, RealFiltration.step_zero]
  exact Sub.top_pow

@[simp] theorem map_map : (φ.map σ).map τ = φ.map (τ.comp σ) := by induction φ <;> simp [*]

@[simp] theorem map_move (g) : (φ.move g).map σ = (φ.map σ).move g := by induction φ <;> simp [*]

@[simp] theorem eval_move (g) : (φ.move g).eval G = (G.action g).app (φ.eval G) := by
  induction φ <;> simp [*, Hom.app_mapSup, Hom.app_infComap, (G.action g).isLax.map_directSum,
    Reduction.app_box, G.step_smul]
  rfl

theorem mem : φ.eval G ∈ G.definableSubspaces ι := by
  have c := G.isClosedUnderMatrices_definableSubspaces
  induction φ with
  | box p => exact c.box_mem fun _ => mem_definableFrom _ _
  | directSum _ _ p q => exact c.directSum p q
  | mapSup _ t _ p q => exact c.mapSup p t q
  | infComap _ t _ p q => exact c.infComap p t q

theorem exists_eq {G : GaussianModel K} {S} (h : S ∈ G.definableSubspaces ι) : ∃ φ : Formula K ι, φ.eval G = S :=
  definableFrom_subset (𝒲 := fun ι _ => {S | ∃ φ : Formula K ι, φ.eval G = S})
    ⟨fun _ _ => ⟨bot, by simp⟩, fun ⟨a, p⟩ t _ ⟨b, q⟩ => ⟨a.mapSup t b, by simp [p, q]⟩,
      fun ⟨a, p⟩ t _ ⟨b, q⟩ => ⟨a.infComap t b, by simp [p, q]⟩⟩ (fun p => ⟨box fun _ => p, by simp⟩) h

end Formula

inductive Expr (K : Type) [Field K] : (ι : Type) → [Fintype ι] → Type 1
  | lat {ι : Type} [Fintype ι] : Formula K ι → ℕ → Expr K ι
  | pow {ι : Type} [Fintype ι] : ℝ → Expr K ι → Expr K ι
  | directSum {ι κ : Type} [Fintype ι] [Fintype κ] : Expr K ι → Expr K κ → Expr K (ι ⊕ κ)
  | mapSup {ι κ : Type} [Fintype ι] [Fintype κ] : Expr K ι → Matrix κ ι (𝓞 K) → Expr K κ → Expr K κ
  | infComap {ι κ : Type} [Fintype ι] [Fintype κ] : Expr K ι → Matrix κ ι (𝓞 K) → Expr K κ → Expr K ι

@[simp] def Expr.map (e : ℕ) : {ι : Type} → {_ : Fintype ι} → Expr K ι → Expr F ι
  | _, _, @lat _ _ _ _ φ n => lat (φ.map σ) (e * n)
  | _, _, @pow _ _ _ _ r a => pow (e * r) (map e a)
  | _, _, @directSum _ _ _ _ _ _ a b => (map e a).directSum (map e b)
  | _, _, @mapSup _ _ _ _ _ _ a t b => (map e a).mapSup (t.map (int σ)) (map e b)
  | _, _, @infComap _ _ _ _ _ _ a t b => (map e a).infComap (t.map (int σ)) (map e b)

theorem Expr.map_map (E : Expr K ι) (e f) : (E.map σ e).map τ f = E.map (τ.comp σ) (f * e) := by
  induction E <;> simp [*, mul_assoc] <;> rfl

variable [NumberField K] [NumberField F] [NumberField H]

@[simp] def Expr.eval {G : GaussianModel K} {𝔭} (L : LocalLattices G.action 𝔭) :
    {ι : Type} → {_ : Fintype ι} → Expr K ι → L.place.Sub ι
  | _, _, @lat _ _ _ _ φ n => L.lattice (φ.eval G) n
  | _, _, @pow _ _ _ _ r a => twist r (eval L a)
  | _, _, @directSum _ _ _ _ _ _ a b => (eval L a).directSum (eval L b)
  | _, _, @mapSup _ _ _ _ _ _ a t b => (eval L a).mapSup (t.map (algebraMap _ _)) (eval L b)
  | _, _, @infComap _ _ _ _ _ _ a t b => (eval L a).infComap (t.map (algebraMap _ _)) (eval L b)

def below (𝔓 : Prime F) : Prime K := letI := σ.toAlgebra; 𝔓.under (𝓞 K)

def ram (𝔓 : Prime F) : ℕ := letI := σ.toAlgebra; 𝔓.asIdeal.ramificationIdx (𝓞 K)

def above (𝔭 : Prime K) : Finset (Prime F) := letI := σ.toAlgebra; (𝔭.finite_setOf_under_eq F).toFinset

@[simp] theorem mem_above {𝔭 𝔓} : 𝔓 ∈ above σ 𝔭 ↔ below σ 𝔓 = 𝔭 := Set.Finite.mem_toFinset _

theorem below_comp (𝔓) : below (τ.comp σ) 𝔓 = below σ (below τ 𝔓) := rfl

theorem ord_map (𝔓 : Prime F) (x : K) : 𝔓.ord (σ x) = ram σ 𝔓 * (below σ 𝔓).ord x :=
  letI := σ.toAlgebra; 𝔓.ord_algebraMap x

theorem ram_comp (𝔓) : ram (τ.comp σ) 𝔓 = ram τ 𝔓 * ram σ (below τ 𝔓) := by
  obtain ⟨x, hx⟩ := (below σ (below τ 𝔓)).valuation_exists_uniformizer K
  have one : (below σ (below τ 𝔓)).ord x = 1 := by simp [HeightOneSpectrum.ord, Valuation.ord, hx]
  have h := ord_map (τ.comp σ) 𝔓 x
  rw [RingHom.comp_apply, ord_map, ord_map, below_comp, one, mul_one, mul_one] at h
  exact mod_cast h.symm

theorem sum_ram (𝔭) : ∑ 𝔓 ∈ above σ 𝔭, w 𝔓 * ram σ 𝔓 = w 𝔭 := by
  let := σ.toAlgebra
  have h : ∑ 𝔓 ∈ above σ 𝔭, ram σ 𝔓 * 𝔓.logNorm = _ := sum_ramificationIdx_mul_logNorm F 𝔭
  have : (0 : ℝ) < Module.finrank K F := mod_cast Module.finrank_pos
  simp only [HeightOneSpectrum.normalizedLogNorm, mul_comm (_ / _), ← mul_div_assoc, ← Finset.sum_div, h,
    ← Module.finrank_mul_finrank ℚ K F, Nat.cast_mul]
  field_simp

theorem disjoint_above (s : Set (Prime K)) : s.PairwiseDisjoint (above σ) :=
  fun _ _ _ _ ne => Finset.disjoint_left.2 (by simp +contextual [ne])

theorem rowNorm_map (p : Matrix κ ι (𝓞 K)) (j) : (p.map (int σ)).rowNorm j ≤ p.rowNorm j := by
  refine Finset.sum_le_sum fun k _ => ?_
  exact (pi_norm_le_iff_of_nonneg (house_nonneg _)).2 fun φ => norm_embedding_le_house _ (φ.comp σ)

theorem size_map (p : Matrix κ ι (𝓞 K)) : (p.map (int σ)).hadamardSize ≤ p.hadamardSize :=
  Matrix.hadamardSize_le (rowNorm_map σ p)

theorem exists_bar : ∃ ρ : 𝓞 (AlgebraicClosure K) →+* 𝓞 (AlgebraicClosure F),
    ∀ a : 𝓞 K, ρ (algebraMap _ _ a) = algebraMap _ _ (int σ a) := by
  let := σ.toAlgebra
  let f : AlgebraicClosure K →ₐ[K] AlgebraicClosure F := IsAlgClosed.lift
  exact ⟨int f.toRingHom, fun a => RingOfIntegers.ext (f.commutes a)⟩

def total {G : GaussianModel F} (L : GlobalLattices G.action) (𝔭 : Prime K) (E : Expr K ι) : ℝ :=
  ∑ 𝔓 ∈ above σ 𝔭, w 𝔓 * val ((E.map σ (ram σ 𝔓)).eval (L 𝔓))

theorem total_comp {G : GaussianModel H} (L : GlobalLattices G.action) (𝔭) (E : Expr K ι) :
    total (τ.comp σ) L 𝔭 E = ∑ 𝔓 ∈ above σ 𝔭, total τ L 𝔓 (E.map σ (ram σ 𝔓)) := by
  classical
  have : above (τ.comp σ) 𝔭 = (above σ 𝔭).biUnion (above τ) := by ext; simp [below_comp]
  rw [total, this, Finset.sum_biUnion (disjoint_above τ _)]
  refine Finset.sum_congr rfl fun 𝔓 _ => Finset.sum_congr rfl fun 𝔔 h => ?_
  rw [Expr.map_map, ram_comp, (mem_above τ).1 h]

def Frames {G : GaussianModel K} {𝔭} (L : LocalLattices G.action 𝔭) : Prop := ∀ (n : ℕ) ξ ζ a b,
  letI V θ c := L.lattice ((G.filtration (.ofCoeffs θ)).step c) n
  V (ξ + ζ) (a + b) ∈ Set.uIcc (V ξ a) (V ζ b)

end Syntax

section Model

variable {K I ι κ : Type} [Field K] [Fintype ι] [Fintype κ] {F : I → Type} [∀ i, Field (F i)]
  (σ : ∀ i, K →+* F i) (U : Ultrafilter I) (B : ∀ i, GaussianModel (F i))

abbrev GlobalLim (M : RankModule K) := Lim σ (B · |>.M.toValuedModule) U (LinearMap.proj ·) M.toValuedModule

theorem exists_rankModule : ∃ (M : RankModule K) (D : GlobalLim σ U B M), ∀ {ι : Type} [Fintype ι] (X),
    (∃ S : M.Sub ι, D.Rep X S) ↔ ∃ φ : Formula K ι, (fun i => (φ.map (σ i)).eval (B i)) = X := by
  obtain ⟨N, _, D, ok⟩ := exists_lim σ (B · |>.M.toValuedModule) U (LinearMap.proj ·) (fun i _ _ h => h i)
    (fun {ι} _ X => ∃ φ : Formula K ι, (fun i => (φ.map (σ i)).eval (B i)) = X) (fun _ _ => ⟨_, .bot, rfl⟩)
    (by rintro _ _ _ _ t _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨⟨a.mapSup t b, by simp⟩, a.infComap t b, by simp⟩)
    fun {ι} _ X _ => ⟨0, Fintype.card ι, fun i => ⟨dim_nonneg (X i), (dim_mono le_top).trans_eq dim_top⟩⟩
  choose b hb using fun (ι : Type) [Fintype ι] => (ok (ι := ι) fun _ => ⊥).2 ⟨.bot, by simp⟩
  choose t ht using fun (ι : Type) [Fintype ι] => (ok (ι := ι) fun _ => ⊤).2 ⟨.top, by simp⟩
  have lo (ι : Type) [Fintype ι] (S) : b ι ≤ S := D.ind S isClosed_Ici fun _ _ h => D.le (hb ι) h fun _ => bot_le
  have hi (ι : Type) [Fintype ι] (S) : S ≤ t ι := D.ind S isClosed_Iic fun _ _ h => D.le h (ht ι) fun _ => le_top
  exact ⟨{ toValuedModule := N, boundedOrder := fun ι _ => { bot := b ι, top := t ι, bot_le := lo ι, le_top := hi ι }
           valuation_bot := fun ι _ => D.val_eq (hb ι) fun _ => dim_bot
           val_top := fun ι _ => D.val_eq (ht ι) fun _ => dim_top }, D, ok⟩

theorem exists_gaussian (i₀ : I) [(B i₀).IsVarianceNormalized] (dims : ∀ i, DimensionsMultiply (B i).action)
    (same : ∀ i x a, dim (((B i).filtration x).step a) = dim (((B i₀).filtration x).step a)) :
    ∃ (G : GaussianModel K) (D : GlobalLim σ U B G.M), G.IsGenerated ∧ G.IsVarianceNormalized ∧
      DimensionsMultiply G.action ∧
      (∀ g {ι : Type} [Fintype ι] {X} {S : G.M.Sub ι}, D.Rep X S →
        D.Rep (fun i => ((B i).action g).app (X i)) ((G.action g).app S)) ∧
      ∀ {ι : Type} [Fintype ι] (φ : Formula K ι), D.Rep (fun i => (φ.map (σ i)).eval (B i)) (φ.eval G) := by
  obtain ⟨M, D, ok⟩ := exists_rankModule σ U B
  obtain ⟨c, hc⟩ := D.exists_action (B · |>.action) fun g ι _ X S h => by
    obtain ⟨φ, rfl⟩ := (ok X).1 ⟨S, h⟩
    exact (ok _).2 ⟨φ.move g, by simp⟩
  have steps (x) : ∃ y : M.Filtration, ∀ a, D.Rep (fun i => ((B i).filtration x).step a) (y.step a) := by
    choose y hy using fun a => (ok fun i => ((B i).filtration x).step a).2
      ⟨.box fun _ => (x, -a), by simp [GaussianModel.step]⟩
    exact ⟨.ofValEqSum (fun _ : Unit => (B i₀).filtration x) y
      (fun a b le => D.le (hy b) (hy a) fun i => RealFiltration.antitone_step _ le)
      (fun a => by simpa using! D.val_eq (hy a) (same · x a)) (by simp), hy⟩
  choose y hy using steps
  have vals (x a) : dim ((y x).step a) = dim (((B i₀).filtration x).step a) := D.val_eq (hy x a) (same · x a)
  have hlayerCake (x a) : layerCakeIntegrand val (y x).step a = layerCakeIntegrand val ((B i₀).filtration x).step a := by
    simp [layerCakeIntegrand, val_eq_dim, vals, apply_ite dim, dim_top, dim_bot]
  have norm (x) : ‖y x‖ ^ 2 = ‖(B i₀).filtration x‖ ^ 2 := by
    simp only [EuclideanCone.norm_def, RealFiltration.dist_zero_sq_eq_integral, hlayerCake]
  let G : GaussianModel K :=
    { M, action := c, filtration := y
      filtration_smul g x := RealFiltration.ext fun a =>
        D.eq (hy _ a) (hc g (hy x a)) fun i => by rw [(B i).filtration_smul]; rfl
      filtration_nnreal_smul r x := by
        obtain rfl | ne := eq_or_ne r 0
        · simpa [EuclideanCone.zero_smul, GaussianModel.filtration_zero] using norm 0
        refine RealFiltration.ext fun a => ?_
        rw [RealFiltration.step_smul ne]
        exact D.eq (hy ..) (hy ..) fun i => by rw [(B i).filtration_nnreal_smul, RealFiltration.step_smul ne]
      filtration_ofCoeffs_add ξ ζ := RealFiltration.eq_coneAdd_of_step_mem_uIcc fun a b =>
        D.uIcc (hy ..) (hy ..) (hy ..) fun i => by
          rw [(B i).filtration_ofCoeffs_add]; exact RealFiltration.step_coneAdd_mem_uIcc ..
      tail_le x r := by rw [hlayerCake, norm]; exact (B i₀).tail_le x r }
  have evals {ι : Type} [Fintype ι] (φ : Formula K ι) :
      D.Rep (fun i => (φ.map (σ i)).eval (B i)) (φ.eval G) := by
    induction φ with
    | box p => exact D.pi _ fun _ => hy ..
    | directSum _ _ p q => exact D.directSum p q
    | mapSup _ t _ p q => exact D.mapSup p t q
    | infComap _ t _ p q => exact D.infComap p t q
  have prod : DimensionsMultiply c := fun S T => by
    simp only [← val_eq_dim]
    refine D.ind S (isClosed_eq (by fun_prop) (by fun_prop)) fun X S hS => ?_
    refine D.ind T (isClosed_eq (by fun_prop) (by fun_prop)) fun Y T hT => ?_
    exact tendsto_nhds_unique (D.tendsto (D.cross (hc _ hS) (hc _ hT)))
      (((D.tendsto hS).mul (D.tendsto hT)).congr fun i => (dims i (X i) (Y i)).symm)
  refine ⟨G, D, ⟨fun ι _ => (D.dense ι).mono ?_⟩, ⟨(norm _).trans GaussianModel.IsVarianceNormalized.norm_sq_eq⟩,
    prod, hc, evals⟩
  rintro S ⟨X, h⟩
  obtain ⟨φ, rfl⟩ := (ok X).1 ⟨S, h⟩
  exact D.eq (evals φ) h (fun _ => rfl) ▸ φ.mem G

variable [NumberField K] [∀ i, NumberField (F i)] (L : ∀ i, GlobalLattices (B i).action)

theorem continuous_lattice {O R : Type} [CommRing O] [Algebra O K] [CommRing R] [Algebra O R] {P : PlaceModule R}
    {M : RankModule K} (L : P.IntegralStructure O M) (n : ℕ) : Continuous fun S : M.Sub ι => L.lattice S n :=
  (lipschitzWith_of_val_sub_le (L.isLax_lattice n).monotone (C := n) fun S T _ => by
    simp only [L.val_lattice, val_eq_dim]; linarith).continuous

theorem exists_local {G : GaussianModel K} (D : GlobalLim σ U B G.M)
    (acts : ∀ g {ι : Type} [Fintype ι] {X} {S : G.M.Sub ι}, D.Rep X S →
      D.Rep (fun i => ((B i).action g).app (X i)) ((G.action g).app S))
    (evals : ∀ {ι : Type} [Fintype ι] (φ : Formula K ι), D.Rep (fun i => (φ.map (σ i)).eval (B i)) (φ.eval G))
    (lengths : ∀ i 𝔓, LengthsMultiply (L i 𝔓)) (frames : ∀ i 𝔓, Frames (L i 𝔓)) (𝔭 : Prime K) :
    ∃ Λ : LocalLattices G.action 𝔭, LengthsMultiply Λ ∧ Frames Λ ∧ ∀ {ι : Type} [Fintype ι] (E : Expr K ι),
      Tendsto (fun i => total (σ i) (L i) 𝔭 E) U (𝓝 (w 𝔭 * val (E.eval Λ))) := by
  choose ρ hρ using fun i => exists_bar (σ i)
  let J := Σ i, above (σ i) 𝔭
  let e (j : J) := ram (σ j.1) j.2
  obtain ⟨s, hs⟩ : ∃ s : I → (J → ℝ) →ₗ[ℝ] ℝ, ∀ i f, s i f = ∑ 𝔓 : above (σ i) 𝔭, w 𝔓.1 / w 𝔭 * f ⟨i, 𝔓⟩ :=
    ⟨fun i => ∑ 𝔓 : above (σ i) 𝔭, (w 𝔓.1 / w 𝔭) • LinearMap.proj ⟨i, 𝔓⟩, by simp⟩
  have wpos := 𝔭.normalizedLogNorm_pos
  have unit (i) : s i (e ·) = 1 := by
    simp only [hs, e, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [Finset.sum_coe_sort _ fun 𝔓 => w 𝔓 * ram (σ i) 𝔓, sum_ram, div_self wpos.ne']
  have affine (i) (a b : I → ℝ) (f : J → ℝ) : s i (fun j => a j.1 * f j + b j.1 * e j) = a i * s i f + b i := by
    rw [← mul_one (b i), ← unit i]
    simp only [hs, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨Q, E, ok, balls, twists⟩ := exists_place (fun j : J => ρ j.1) U s (fun j => (L j.1 j.2).place) e
    (fun i f g le => by
      rw [hs, hs]
      exact Finset.sum_le_sum fun 𝔓 _ =>
        mul_le_mul_of_nonneg_left (le _) (div_pos 𝔓.1.normalizedLogNorm_pos wpos).le) unit
  have mats {ι κ : Type} (t : Matrix κ ι (𝓞 K)) (i) :
      (t.map (algebraMap _ _)).map (ρ i) = (t.map (int (σ i))).map (algebraMap _ _) :=
    Matrix.ext fun _ _ => hρ ..
  obtain ⟨c, hc⟩ := E.exists_action (fun j => (L j.1 j.2).placeAction.hom) fun g ι _ X S h => by
    obtain ⟨a, b, h⟩ := (ok X).1 ⟨S, h⟩
    refine (ok _).2 ⟨a, b, fun j => ?_⟩
    simpa only [Action.app_ball] using ((L j.1 j.2).placeAction.hom g).isLax.monotone.mapsTo_Icc (h j)
  let act : Q.Action Symmetry := ⟨c, fun g => by
    simpa [ball] using E.eq (hc g (balls 0 Unit)) (balls 0 Unit) fun j => Action.app_ball .., fun g r S =>
    E.ind S (isClosed_eq (by unfold twist; fun_prop) (by unfold twist; fun_prop)) fun X S h =>
      E.eq (hc g (twists r h)) (twists r (hc g h)) fun j => Action.app_twist ..⟩
  let Rel {ι : Type} [Fintype ι] (X : ∀ i, (B i).M.Sub ι) (A : Q.genericFibre.Sub ι) :=
    ∀ n : ℕ, E.Rep (fun j => (L j.1 j.2).lattice (X j.1) (e j * n)) (A.1 n)
  have rays {ι : Type} [Fintype ι] (X : ∀ i, (B i).M.Sub ι) : ∃ A, Rel X A := by
    choose A hA using fun n : ℕ => (ok fun j => (L j.1 j.2).lattice (X j.1) (e j * n)).2
      ⟨n, 0, fun j => by simpa using ((L j.1 j.2).isRay (X j.1)).mem_Icc (e j * n)⟩
    refine ⟨⟨A, fun q => funext fun n => ?_⟩, hA⟩
    refine E.eq (E.sup (E.inf (balls 0 ι) (twists _ (hA _))) (balls n ι)) (hA n) fun j => ?_
    simpa [layer] using ((L j.1 j.2).isRay (X j.1)).layer_eq (s := e j * q.1) (n := e j * n)
      (m := e j * (q.1 + n + q.2)) (by simp [mul_add])
  have ranks {ι : Type} [Fintype ι] {X} {S : G.M.Sub ι} {A} (h : D.Rep X S) (r : Rel X A) : val A = val S := by
    refine tendsto_nhds_unique ((E.tendsto (r 1)).add_const (Fintype.card ι : ℝ)) ((D.tendsto h).congr fun i => ?_)
    have := affine i 0 (fun i => dim (X i) - Fintype.card ι) 0
    simp only [Pi.zero_apply, zero_mul, zero_add, mul_comm (_ - _ : ℝ)] at this
    simp only [IntegralStructure.val_lattice, mul_one, this, sub_add_cancel]
    rfl
  obtain ⟨r, hr⟩ := D.exists_reduction (algebraMap (𝓞 K) _) Rel (fun _ => rays _)
    (fun t h h' m => mem_hom_ray_iff.2 fun n => E.hom (h n) (h' n) fun j => by
      rw [mats]; exact ((L j.1 j.2).isLax_lattice _).mem_hom _ (m j.1))
    fun hS hT p q => by rw [ranks hS p, ranks hT q]
  let Λ : LocalLattices G.action 𝔭 :=
    { place := Q, toReduction := r, placeAction := act
      isValuedBy := ⟨fun a => mod_cast 𝔭.ord_algebraMap_nonneg a, fun a => E.hom (balls ..) (balls ..) fun j => by
        have h := (L j.1 j.2).isValuedBy.smul_mem (int (σ j.1) a)
        have ord : j.2.1.ord (int (σ j.1) a : F j.1) = e j * 𝔭.ord (a : K) :=
          (ord_map (σ j.1) j.2.1 a).trans (by rw [(mem_above _).1 j.2.2])
        rw [ord, Int.cast_mul, Int.cast_natCast, ← hρ] at h
        rw [mul_zero]
        convert h using 1
        exact Matrix.ext fun _ _ => by simp [-algebraMap_smul]⟩
      isEquivariant := fun g ι _ S => D.ind S (isClosed_eq (by fun_prop) (by generalize act.genericFibre g = f; fun_prop)) fun X S h =>
        Subtype.ext <| funext fun n => E.eq (hr (acts g h) n) (hc g (hr h n)) fun j =>
          IntegralStructure.lattice_app (L j.1 j.2).isEquivariant .. }
  have steps (x a) : D.Rep (fun i => ((B i).filtration x).step a) ((G.filtration x).step a) := by
    simpa [GaussianModel.step] using evals (.box fun _ : Unit => (x, -a))
  refine ⟨Λ, fun {ι κ} _ _ S n Y hY => ?_, fun n ξ ζ a b => E.uIcc (hr (steps ..) n) (hr (steps ..) n)
    (hr (steps ..) n) fun j => frames j.1 j.2 (e j * n) ξ ζ a b, fun {ι} _ X => ?_⟩
  ·
    let lat (S : G.M.Sub ι) : Q.Sub ι := Λ.lattice S n
    suffices ∀ Y : Q.Sub κ, val (meet c (lat S) (Y ⊓ Q.ball 0 κ ⊔ Q.ball n κ)) +
        n * (Fintype.card ι * Fintype.card κ) = val S * (val (Y ⊓ Q.ball 0 κ ⊔ Q.ball n κ) + n * Fintype.card κ) by
      have h := this Y
      rwa [show Y ⊓ Q.ball 0 κ ⊔ Q.ball n κ = Y from by rw [inf_of_le_left hY.2, sup_of_le_left hY.1]] at h
    intro Y
    have cont : Continuous lat := continuous_lattice Λ.toIntegralStructure n
    refine D.ind S (isClosed_eq ((continuous_val.comp ((continuous_meet c).comp₂ cont continuous_const)).add_const _)
      (by fun_prop)) fun X S hS => ?_
    refine E.ind Y (isClosed_eq (by fun_prop) (by fun_prop)) fun Z Y hY => ?_
    have cut := E.sup (E.inf hY (balls 0 κ)) (balls n κ)
    refine tendsto_nhds_unique ((E.tendsto (E.cross (hc _ (hr hS n)) (hc _ cut))).add_const _)
      (((D.tendsto hS).mul ((E.tendsto cut).add_const _)).congr fun i => ?_)
    rw [← sub_eq_iff_eq_add, mul_add, add_sub_assoc]
    refine (affine i (fun i => dim (X i))
      (fun i => dim (X i) * (n * Fintype.card κ) - n * (Fintype.card ι * Fintype.card κ)) _).symm.trans
      (congrArg _ (funext fun j => ?_))
    have h := lengths j.1 j.2 (X j.1) (e j * n) (Z j ⊓ (L j.1 j.2).ball 0 κ ⊔ (L j.1 j.2).ball (e j * n : ℕ) κ)
      ⟨le_sup_right, sup_le inf_le_right (ball_antitone (Nat.cast_nonneg _))⟩
    simp only [Nat.cast_mul, meet, mul_zero] at h ⊢
    linarith
  · have h : E.Rep (fun j => (X.map (σ j.1) (e j)).eval (L j.1 j.2)) (X.eval Λ) := by
      induction X with
      | lat φ n => exact hr (evals φ) n
      | pow r _ p => exact twists r p
      | directSum _ _ p q => exact E.directSum p q
      | mapSup _ t _ p q => exact E.congr (E.mapSup p _ q) fun j => by rw [mats]; rfl
      | infComap _ t _ p q => exact E.congr (E.infComap p _ q) fun j => by rw [mats]; rfl
    refine ((E.tendsto h).const_mul (w 𝔭)).congr fun i => ?_
    rw [hs, total, Finset.mul_sum, ← Finset.sum_coe_sort (above (σ i) 𝔭)]
    exact Finset.sum_congr rfl fun 𝔓 _ => by rw [← mul_assoc, mul_div_cancel₀ _ wpos.ne']

end Model

section Height

variable {K I ι κ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] {F : I → Type} [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] {σ : ∀ i, K →+* F i} {l : Filter I} {B : ∀ i, GaussianModel (F i)}
  {L : ∀ i, GlobalLattices (B i).action} {G : GaussianModel K} {Λ : GlobalLattices G.action}

theorem exists_chain (lim : ∀ 𝔭 {ι : Type} [Fintype ι] (E : Expr K ι),
      Tendsto (fun i => total (σ i) (L i) 𝔭 E) l (𝓝 (w 𝔭 * val (E.eval (Λ 𝔭)))))
    {T : G.M.Sub ι} {S : G.M.Sub κ} {x} (h : Λ.IsBuiltFrom (range G.step) T S x) (φ : Formula K κ)
    (eq : φ.eval G = S) : ∃ (ψ : Formula K ι) (y : I → ℝ), ψ.eval G = T ∧ Tendsto y l (𝓝 x) ∧
      ∀ i, (L i).IsBuiltFrom (range (B i).step) ((ψ.map (σ i)).eval (B i)) ((φ.map (σ i)).eval (B i)) (y i) := by
  classical
  induction h with
  | refl => exact ⟨φ, _, eq, tendsto_const_nhds, fun _ => .refl⟩
  | box mem _ ih =>
    choose p hp using mem
    obtain ⟨ψ, y, hψ, hy, built⟩ := ih (φ.directSum (.box p)) (by simp [eq, hp])
    exact ⟨ψ, _, hψ, hy.add_const _, fun i => .box (fun k => ⟨p k, rfl⟩) (built i)⟩
  | map f _ hC ih =>
    obtain ⟨ψ, y, hψ, hy, built⟩ := ih (φ.mapSup (Matrix.selectionMatrix K f) .bot) (by simp [eq, hC, Sub.map])
    exact ⟨ψ, y, hψ, hy, fun i => .map f (built i) (by simp [Sub.map, Matrix.selectionMatrix_map])⟩
  | @infKer κ ρ _ _ A p s n x x' _ price ih =>
    subst eq
    obtain ⟨ψ, y, hψ, hy, built⟩ := ih (φ.infComap (p.mapAlgebraMap K) .bot) (by simp [Sub.infKer])
    have mats (i) : (p.mapAlgebraMap K).map (σ i) = (p.map (int (σ i))).mapAlgebraMap (F i) := rfl
    let index (i) := ∑ 𝔭 ∈ s, ∑ 𝔓 ∈ above (σ i) 𝔭,
      w 𝔓 * (L i 𝔓).truncatedIndex (p.map (int (σ i))) ((φ.map (σ i)).eval (B i)) (ram (σ i) 𝔓 * n)
    have near : Tendsto index l (𝓝 (Λ.index s n p (φ.eval G))) := tendsto_finsetSum _ fun 𝔭 _ => by
      simpa only [total, ← Finset.sum_sub_distrib, ← mul_sub, Expr.map, Expr.eval, Formula.map, Formula.eval,
        Formula.map_bot, Formula.eval_bot, IntegralStructure.lattice_bot, mats] using!
        (lim 𝔭 (.lat (φ.mapSup (p.mapAlgebraMap K) .bot) n)).sub (lim 𝔭 (.mapSup (.lat φ n) p (.lat .bot n)))
    refine ⟨ψ, fun i => y i - index i + (x' - (x - Λ.index s n p (φ.eval G))), hψ,
      by simpa using (hy.sub near).add_const (x' - (x - Λ.index s n p (φ.eval G))), fun i => ?_⟩
    let s' := s.biUnion (above (σ i))
    have le : index i ≤ (L i).index s' (s'.sup (ram (σ i)) * n) (p.map (int (σ i))) ((φ.map (σ i)).eval (B i)) := by
      simp only [index, ← Finset.sum_biUnion (disjoint_above _ _)]
      exact Finset.sum_le_sum fun 𝔓 h => mul_le_mul_of_nonneg_left
        ((L i 𝔓).truncatedIndex_mono _ _ (Nat.mul_le_mul_right _ (Finset.le_sup h))) 𝔓.normalizedLogNorm_pos.le
    refine .infKer (p.map (int (σ i))) s' (s'.sup (ram (σ i)) * n) (x := y i) ?_ (by linarith [size_map (σ i) p])
    simpa only [Formula.map, Formula.eval, Formula.map_bot, Formula.eval_bot] using! built i

theorem hadamard_of_limit [l.NeBot] (lim : ∀ 𝔭 {ι : Type} [Fintype ι] (E : Expr K ι),
      Tendsto (fun i => total (σ i) (L i) 𝔭 E) l (𝓝 (w 𝔭 * val (E.eval (Λ 𝔭)))))
    (had : ∀ i, (L i).HadamardBound (range (B i).step)) : Λ.HadamardBound (range G.step) := fun x h => by
  obtain ⟨ψ, y, -, hy, built⟩ := exists_chain lim h .bot (by simp)
  exact ge_of_tendsto' hy fun i => had i _ (by convert built i <;> exact Subsingleton.elim ..)

variable (G Λ) in
def heights : Set (G.Definable → ℝ) :=
  additiveValues (fun T S => Λ.IsBuiltFrom (range G.step) T.sub S.sub) ∩
    {η | ∀ (g : LocalPerm) S, η (g • S) = η S}

theorem isCompact_heights (had : Λ.HadamardBound (range G.step)) : IsCompact (heights G Λ) :=
  had.isIncrementBoundRelationPrice_of_hadamard.isCompact_additiveValues.inter_right <| by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

variable (G) in
def Formula.value (φ : Formula K ι) : G.Definable := ⟨φ.eval G, φ.mem G⟩

theorem Formula.value_eq {φ : Formula K ι} {S h} (eq : φ.eval G = S) : φ.value G = ⟨S, h⟩ := by
  subst eq; rfl

theorem Formula.exists_value (S : G.Definable) : ∃ (ι : Type) (_ : Fintype ι) (φ : Formula K ι), φ.value G = S :=
  have ⟨φ, h⟩ := Formula.exists_eq S.mem
  ⟨_, _, φ, Formula.value_eq h⟩

theorem exists_restrict {F : Type} [Field F] [NumberField F] {σ : K →+* F} {B : GaussianModel F}
    {L : GlobalLattices B.action}
    (a : ∀ {ι : Type} [Fintype ι] (φ : Formula K ι), dim ((φ.map σ).eval B) = dim (φ.eval G))
    (b : ∀ 𝔭 {ι : Type} [Fintype ι] (E : Expr K ι), total σ L 𝔭 E = w 𝔭 * val (E.eval (Λ 𝔭)))
    {η} (h : η ∈ heights B L) :
    ∃ θ ∈ heights G Λ, ∀ {ι : Type} [Fintype ι] (φ : Formula K ι), θ (φ.value G) = η ((φ.map σ).value B) := by
  classical
  have same {ι : Type} [Fintype ι] {φ ψ : Formula K ι} (eq : φ.eval G = ψ.eval G) :
      (φ.map σ).value B = (ψ.map σ).value B := Formula.value_eq <| dist_eq_zero.1 <| by
    have := a (φ.infComap 1 ψ)
    simp [eq] at this
    simp only [dist_eq_val_add_sub, val_eq_dim, this, a, eq]; ring
  choose f hf using fun S : G.Definable => Formula.exists_eq S.mem
  obtain ⟨θ, hθ⟩ : ∃ θ : G.Definable → ℝ, ∀ {ι : Type} [Fintype ι] (φ : Formula K ι),
      θ (φ.value G) = η ((φ.map σ).value B) :=
    ⟨fun S => η (((f S).map σ).value B), fun φ => congrArg η (same (hf (φ.value G)))⟩
  have zero {K : Type} [Field K] [NumberField K] (G : GaussianModel K) : (.bot : Formula K Empty).value G = 0 :=
    Formula.value_eq (by simp)
  have move {K ι : Type} [Field K] [NumberField K] [Fintype ι] (G : GaussianModel K) (φ : Formula K ι)
      (g : LocalPerm) : (φ.move (.ofLocalPerm g)).value G = g • φ.value G := Formula.value_eq (φ.eval_move ..)
  refine ⟨θ, ⟨⟨⟨?_, fun S T x built => ?_⟩, fun S T => ?_⟩, fun g S => ?_⟩, hθ⟩
  · rw [← zero, hθ, Formula.map_bot, zero, h.1.1.1]
  all_goals obtain ⟨ι, _, φ, rfl⟩ := Formula.exists_value S
  · obtain ⟨ψ, y, hψ, hy, built⟩ := exists_chain (l := pure ()) (σ := fun _ => σ) (L := fun _ => L)
      (fun 𝔭 _ _ E => by simp [b]) built φ rfl
    rw [← show ψ.value G = T from Formula.value_eq hψ, hθ, hθ]
    exact ge_of_tendsto' (hy.const_add _) fun i => h.1.1.2 _ _ _ (built i)
  · obtain ⟨κ, _, ψ, rfl⟩ := Formula.exists_value T
    rw [hθ, hθ, ← h.1.2]
    exact hθ (φ.directSum ψ)
  · rw [← move, hθ, hθ, Formula.map_move, move, h.2]

theorem exists_degree {η} (h : η ∈ heights G Λ) : ∃ d : SubspaceHeight Λ G.definableSubspaces,
    (∀ (g : LocalPerm) S, d.deg (g • S) = d.deg S) ∧ (fun S => d.η S.sub) = η := by
  classical
  obtain ⟨⟨hη, additive⟩, invariant⟩ := h
  have closed := G.isClosedUnderMatrices_definableSubspaces
  have top_mem : ⊤ ∈ G.definableSubspaces Unit := by simpa using Formula.mem G (ι := Unit) .top
  let d : SubspaceHeight Λ G.definableSubspaces :=
    { isClosedUnderMatrices := closed, top_mem
      η A := if mem : A ∈ G.definableSubspaces _ then η ⟨A, mem⟩ else 0
      nonneg A hA := by simpa [hA, hη.1] using hη.2 ⟨A, hA⟩ 0 0 GlobalLattices.isBuiltFrom_zero
      directSum A hA B hB := by simpa [hA, hB, closed.directSum] using! additive ⟨A, hA⟩ ⟨B, hB⟩
      infKer_add_le A hA p s n := by
        have kernel := closed.infKer (p.mapAlgebraMap K) A hA
        simpa [hA, kernel, ← add_sub_assoc, le_sub_iff_add_le] using
          hη.2 ⟨A, hA⟩ ⟨_, kernel⟩ (p.hadamardSize - Λ.index s n p A) (.infKer p s n .refl (by simp))
      top_le ι _ := by
        have built := GlobalLattices.isBuiltFrom_box (L := Λ) fun _ : ι => G.top_mem_range_step
        rw [← Sub.pow, Sub.top_pow] at built
        simpa [closed.top top_mem, hη.1] using hη.2 0 ⟨⊤, closed.top top_mem ι⟩ _ built }
  have same (g : LocalPerm) {ι : Type} [Fintype ι] (A) (hA : A ∈ G.definableSubspaces ι) :
      d.η (g • A) = d.η A := by
    simpa [d, hA, G.smul_mem_definableSubspaces g hA] using! invariant g ⟨A, hA⟩
  exact ⟨d, fun g S => by simp only [SubspaceHeight.deg, d.boxDeg_eq_of_invariant same],
    funext fun S => by simp [d, S.mem]⟩

end Height

section Main

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']

structure IsGood (A : AdelicModel K) : Prop where
  dims : DimensionsMultiply A.action
  lengths : ∀ 𝔭, LengthsMultiply (A.lattices 𝔭)
  frames : ∀ 𝔭, Frames (A.lattices 𝔭)
  prices : (fun S => A.degree.η S.sub) ∈ heights A.toGaussianModel A.lattices

structure Extends (σ : K →+* K') (A : AdelicModel K) (A' : AdelicModel K') : Prop where
  a : ∀ {ι : Type} [Fintype ι] (φ : Formula K ι),
    dim ((φ.map σ).eval A'.toGaussianModel) = dim (φ.eval A.toGaussianModel)
  b : ∀ 𝔭 {ι : Type} [Fintype ι] (E : Expr K ι), total σ A'.lattices 𝔭 E = w 𝔭 * val (E.eval (A.lattices 𝔭))
  c : ∀ {ι : Type} [Fintype ι] (φ : Formula K ι),
    A'.degree.η ((φ.map σ).eval A'.toGaussianModel) = A.degree.η (φ.eval A.toGaussianModel)

theorem exists_system {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I] (F : I → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (f : ∀ {k l}, k ≤ l → F k →+* F l)
    (comp : ∀ {k l m} (h : k ≤ l) (h' : l ≤ m), (f h').comp (f h) = f (h.trans h')) :
    ∃ A : ∀ k, AdelicModel (F k), (∀ k, IsGood (A k)) ∧ ∀ k l (h : k ≤ l), Extends (f h) (A k) (A l) := by
  choose B dims lengths frames η₀ _ _ _ prices using fun i => price_exists_invariant_height_model (F i)
  have had (i) : (B i).lattices.HadamardBound (range (B i).toGaussianModel.step) :=
    fun x h => by linarith [prices i 0 0 x h]
  obtain ⟨U, up⟩ : ∃ U : ∀ k : I, Ultrafilter {l // k ≤ l}, ∀ {k l : I} (h : k ≤ l),
      Tendsto (fun m : {m // l ≤ m} => (⟨m.1, h.trans m.2⟩ : {m // k ≤ m})) (U l) (U k) :=
    ⟨fun k => (Ultrafilter.of atTop).comap Subtype.val_injective
      (Ultrafilter.of_le _ (by simpa using! Ici_mem_atTop k)), fun h => tendsto_comap_iff.2 tendsto_comap⟩
  choose G D gen norm prod acts evals using fun k => exists_gaussian (fun l : {l // k ≤ l} => f l.2) (U k)
    (fun l => (B l).toGaussianModel) ⟨k, le_rfl⟩ (fun l => dims l) fun l x a => by
      obtain ⟨g, ξ, rfl⟩ := x.exists_eq
      rw [dim_step _ (dims _), dim_step _ (dims _)]
  choose Λ len fr lim using fun k => exists_local _ _ _ (fun l : {l // k ≤ l} => (B l).lattices) (D k) (acts k)
    (evals k) (fun l => lengths l) fun l 𝔓 n => frames l n 𝔓
  have a {k l} (h : k ≤ l) {ι : Type} [Fintype ι] (φ : Formula (F k) ι) :
      dim ((φ.map (f h)).eval (G l)) = dim (φ.eval (G k)) :=
    tendsto_nhds_unique ((D l).tendsto (evals l _))
      ((((D k).tendsto (evals k φ)).comp (up h)).congr fun m => by simp [comp])
  have b {k l} (h : k ≤ l) (𝔭) {ι : Type} [Fintype ι] (E : Expr (F k) ι) :
      total (f h) (Λ l) 𝔭 E = w 𝔭 * val (E.eval (Λ k 𝔭)) :=
    tendsto_nhds_unique (tendsto_finsetSum _ fun 𝔓 _ => lim l 𝔓 _)
      (((lim k 𝔭 E).comp (up h)).congr fun m => by rw [← total_comp, comp]; rfl)
  have bound (k) := hadamard_of_limit (Λ := Λ k) (lim k) fun l => had l
  choose η₁ mem inv using fun k => (bound k).exists_invariant
  choose θ hθ res using fun k (l : {l // k ≤ l}) => exists_restrict (Λ := Λ k) (a l.2) (b l.2) ⟨mem l, inv l⟩
  choose η hη near using fun k => (isCompact_heights (bound k)).ultrafilter_le_nhds ((U k).map (θ k))
    (tendsto_principal.2 (.of_forall (hθ k)))
  choose d fixed eq using fun k => exists_degree (hη k)
  obtain rfl := funext eq
  refine ⟨fun k => { toGaussianModel := G k, lattices := Λ k, lattice_step_mem_uIcc := (fr k · 1), degree := d k
                     deg_action := fixed k }, fun k => ⟨prod k, len k, fr k, hη k⟩, fun k l h => ⟨a h, b h, fun φ => ?_⟩⟩
  exact tendsto_nhds_unique (tendsto_pi_nhds.1 (near l) ((φ.map (f h)).value _))
    (((tendsto_pi_nhds.1 (near k) (φ.value _)).comp (up h)).congr fun m => by simp [res, comp])

abbrev Fields (Ω : Type) [Field Ω] [CharZero Ω] := {K : IntermediateField ℚ Ω // FiniteDimensional ℚ K}

instance instNumberFieldSubtypeMemIntermediateFieldRatValFiniteDimensional {Ω : Type} [Field Ω] [CharZero Ω] (K : Fields Ω) : NumberField K.1 := { to_finiteDimensional := K.2 }

theorem proposition_one (Ω : Type) [Field Ω] [CharZero Ω] : ∃ A : ∀ K : Fields Ω, AdelicModel K.1,
    (∀ K, IsGood (A K)) ∧
      ∀ (K K' : Fields Ω) (h : K.1 ≤ K'.1), Extends (IntermediateField.inclusion h).toRingHom (A K) (A K') := by
  have : Nonempty (Fields Ω) := ⟨⊥, inferInstance⟩
  have : IsDirectedOrder (Fields Ω) := ⟨fun ⟨K, _⟩ ⟨L, _⟩ =>
    ⟨⟨K ⊔ L, inferInstance⟩, le_sup_left (a := K), le_sup_right (a := K)⟩⟩
  exact exists_system (fun K : Fields Ω => K.1) (fun h => (IntermediateField.inclusion h).toRingHom) fun _ _ => rfl

end Main

section Uses

variable {K ι κ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] (A : AdelicModel K)

theorem frame_distributive (g : LocalPerm) : ∃ D : Sublattice (A.M.Sub Unit), D.IsDistributive ∧
    ∀ ξ a, (A.filtration (g • ofCoeffs ξ)).step a ∈ D := by
  have flat : IsFlat (range fun ξ => g • A.filtration (ofCoeffs ξ)) := by
    refine ⟨⟨0, by simp [ofCoeffs_zero, GaussianModel.filtration_zero, group_smul_zero]⟩, ?_, ?_⟩
    · rintro _ _ ⟨ξ, rfl⟩ ⟨ζ, rfl⟩
      exact ⟨ξ + ζ, by simp only [A.filtration_ofCoeffs_add, group_smul_coneAdd]⟩
    · rintro _ ⟨η, rfl⟩ _ ⟨ξ, rfl⟩ _ ⟨ζ, rfl⟩
      simp only [← group_smul_coneAdd, inner_group_smul, ← A.filtration_ofCoeffs_add, inner_add]
  obtain ⟨D, h, -, mem⟩ := flat.exists_isDistributive
  exact ⟨D, h, fun ξ => mem _ ⟨ξ, GaussianModel.smul_filtration ..⟩⟩

theorem ideal_pow (𝔭 : Prime K) {n : ℕ} {a} (h : a ∈ 𝔭.asIdeal ^ n) :
    algebraMap _ (𝓞 (AlgebraicClosure K)) a • 1 ∈ ((A.lattices 𝔭).ball 0 Unit).hom ((A.lattices 𝔭).ball n Unit) := by
  obtain rfl | ne := eq_or_ne a 0
  · simp
  exact Sub.hom_mono le_rfl (ball_antitone (mod_cast (𝔭.natCast_le_ord_algebraMap_iff (K := K) ne).2 h))
    ((A.lattices 𝔭).isValuedBy.smul_mem a)

theorem ball_inf_lattice (𝔭) (S : A.M.Sub ι) (j n : ℕ) :
    (A.lattices 𝔭).ball j ι ⊓ (A.lattices 𝔭).lattice S (j + n) = twist j ((A.lattices 𝔭).lattice S n) := by
  rw [← ((A.lattices 𝔭).isRay S).ball_inf_twist j n, twist_inf, twist_ball, ← twist_add]
  simp

variable {A}

theorem IsGood.frame (h : IsGood A) (g : LocalPerm) (𝔭) (n : ℕ) (ξ ζ a b) :
    letI V θ c := (A.lattices 𝔭).lattice ((A.filtration (g • ofCoeffs θ)).step c) n
    V (ξ + ζ) (a + b) ∈ Set.uIcc (V ξ a) (V ζ b) := by
  have move (x c) : (A.lattices 𝔭).lattice ((A.filtration (g • x)).step c) n = _ :=
    (congrArg (fun y => (A.lattices 𝔭).lattice (y.step c) n) (A.filtration_smul (.ofLocalPerm g) x)).trans
      (IntegralStructure.lattice_app (A.lattices 𝔭).isEquivariant (.ofLocalPerm g) ((A.filtration x).step c) n)
  simpa only [move, Set.uIcc, mem_Icc, ← Hom.app_inf, ← Hom.app_sup, Hom.app_le_app_iff] using h.frames 𝔭 n ξ ζ a b

theorem IsGood.step_le (h : IsGood A) (p) : A.degree.η (A.toGaussianModel.step p) ≤ Real.log 2 := by
  have := h.prices.1.1.2 0 ((Formula.box fun _ : Unit => p).value _) _
    (GlobalLattices.isBuiltFrom_box fun _ => ⟨p, rfl⟩)
  rw [h.prices.1.1.1] at this
  simpa [Formula.value] using! this

theorem IsGood.select_le (h : IsGood A) (f : κ → ι) {S} (hS : S ∈ A.toGaussianModel.definableSubspaces ι) :
    A.degree.η (S.map (Matrix.selectionMatrix K f)) ≤ A.degree.η S := by
  simpa using h.prices.1.1.2 ⟨S, hS⟩ ⟨_, A.degree.isClosedUnderMatrices.map _ _ hS⟩ 0 (.map f .refl rfl)

theorem IsGood.boxDeg_eq (h : IsGood A) (ϱ) (g : LocalPerm) (S : A.M.Sub ι) :
    A.degree.boxDeg ϱ (g • S) = A.degree.boxDeg ϱ S :=
  A.degree.boxDeg_eq_of_invariant (fun g _ _ S hS => h.prices.2 g ⟨S, hS⟩) ϱ g

theorem Extends.boxDeg_le {K' : Type} [Field K'] [NumberField K'] {σ : K →+* K'} {A' : AdelicModel K'}
    (h : Extends σ A A') {ϱ : ι → ℝ} (pos : ∀ j, 0 < ϱ j) (φ : Formula K ι) :
    A.degree.boxDeg ϱ (φ.eval A.toGaussianModel) ≤ A'.degree.boxDeg ϱ ((φ.map σ).eval A'.toGaussianModel) := by
  classical
  refine le_of_forall_lt_imp_le_of_dense fun c lt => ?_
  obtain ⟨y, P, image, fits, lt⟩ := (SubspaceHeight.eventually_exists_of_lt_boxDeg (φ.mem _) pos lt).exists
  obtain ⟨ψ, hψ⟩ := Formula.exists_eq P.mem
  let Q : A'.degree.Presentation ι := ⟨_, P.p.map (int σ), (ψ.map σ).mem _⟩
  have mats : (P.p.mapAlgebraMap K).map σ = (P.p.map (int σ)).mapAlgebraMap K' := rfl
  let χ := ψ.mapSup (P.p.mapAlgebraMap K) .bot
  have low : χ.eval A.toGaussianModel = φ.eval _ := by
    simpa only [χ, Formula.eval, Formula.eval_bot, hψ] using! image
  have high : (χ.map σ).eval A'.toGaussianModel = Q.image := by
    simp only [χ, Formula.map, Formula.eval, Formula.map_bot, Formula.eval_bot]; rfl
  have image' : Q.image = (φ.map σ).eval _ := dist_eq_zero.1 <| by
    have := h.a (χ.infComap 1 φ)
    rw [Formula.map, Formula.eval, Formula.eval, Matrix.map_one _ σ.map_zero σ.map_one, Sub.infComap_one,
      Sub.infComap_one, low, inf_idem] at this
    simp only [← high, dist_eq_val_add_sub, val_eq_dim, this, h.a, low]; ring
  have kernel : A'.degree.η Q.kernel = A.degree.η P.kernel := by
    simpa only [Formula.map, Formula.eval, Formula.map_bot, Formula.eval_bot, hψ] using!
      h.c (ψ.infComap (P.p.mapAlgebraMap K) .bot)
  have source : A'.degree.η Q.A = A.degree.η P.A := (h.c ψ).trans (by rw [hψ])
  have cut (𝔭 n) : ∑ 𝔓 ∈ above σ 𝔭, w 𝔓 * (A'.lattices 𝔓).truncatedIndex Q.p Q.A (ram σ 𝔓 * n) =
      w 𝔭 * (A.lattices 𝔭).truncatedIndex P.p P.A n := by
    simpa only [χ, total, ← Finset.sum_sub_distrib, ← mul_sub, Expr.map, Expr.eval, Formula.map, Formula.eval,
      Formula.map_bot, Formula.eval_bot, IntegralStructure.lattice_bot, mats, hψ] using!
      congrArg₂ (· - ·) (h.b 𝔭 (.lat χ n)) (h.b 𝔭 (.mapSup (.lat ψ n) P.p (.lat .bot n)))
  have index : P.index ≤ Q.index := hasSum_le_of_sum_le P.hasSum_index fun s =>
    le_of_tendsto' (tendsto_finsetSum s fun 𝔭 _ => (tendsto_atTop_ciSup
      ((A.lattices 𝔭).truncatedIndex_mono ..) (P.bddAbove_truncatedIndex 𝔭)).const_mul _) fun n => by
      simp only [← cut, ← Finset.sum_biUnion (disjoint_above _ _)]
      exact (Finset.sum_le_sum fun 𝔓 _ => mul_le_mul_of_nonneg_left (le_ciSup (Q.bddAbove_truncatedIndex 𝔓) _)
        𝔓.normalizedLogNorm_pos.le).trans (sum_le_hasSum _ (fun 𝔓 _ => Q.mul_index_nonneg 𝔓) Q.hasSum_index)
  have le := SubspaceHeight.Presentation.FitsIn.le_boxDeg (P := Q) (ϱ := ϱ)
    ⟨fits.pos, fun j => (rowNorm_map σ P.p j).trans (fits.le j)⟩ image'
  simp only [SubspaceHeight.Presentation.deg, h.a] at le lt
  linarith

def coker {R : Type} [CommRing R] (P : PlaceModule R) (c : R) (n : ℝ) : ℝ :=
  -val ((P.ball 0 Unit).mapSup (c • 1) (P.ball n Unit))

theorem coker_pow {R : Type} [CommRing R] (P : PlaceModule R) (c : R) (n : ℝ) (k : ℕ) :
    k * coker P c n ≤ coker P (c ^ k) (k * n) := by
  induction k with
  | zero => simp [coker, val_ball]
  | succ k ih =>
    let Y := (P.ball 0 Unit).mapSup (c ^ k • 1) (P.ball (k * n) Unit)
    have image : (P.ball 0 Unit).mapSup (c ^ (k + 1) • 1) (P.ball (k * n + n) Unit) ≤
        Y.mapSup (c • 1) (P.ball (k * n + n) Unit) := Sub.mapSup_le_iff.2 ⟨by
      simpa [pow_succ, mul_smul] using Sub.mul_mem_hom (Sub.mem_hom_mapSup Y (c • 1) (P.ball (k * n + n) Unit))
        (Sub.mem_hom_mapSup (P.ball 0 Unit) (c ^ k • 1) (P.ball (k * n) Unit)), Sub.right_le_mapSup ..⟩
    have kernel : twist (k * n) ((P.ball 0 Unit).infComap (c • 1) (P.ball n Unit)) ≤
        Y.infComap (c • 1) (P.ball (k * n + n) Unit) := by
      rw [twist_infComap, twist_ball, twist_ball, add_zero]
      exact Sub.infComap_mono (Sub.right_le_mapSup ..) le_rfl
    have p := val_mapSup_add_val_infComap Y (c • 1) (P.ball (k * n + n) Unit)
    have q := val_mapSup_add_val_infComap (P.ball 0 Unit) (c • 1) (P.ball n Unit)
    replace kernel := val_mono kernel
    simp only [coker, val_ball, val_twist, Fintype.card_unit, Nat.cast_succ, Nat.cast_zero, add_mul, one_mul] at *
    linarith [val_mono image]

variable (A) in
theorem scalar_eq {m : ℕ} (hm : m ≠ 0) (𝔭 : Prime K) : ∀ᶠ n : ℕ in atTop,
    ((A.lattices 𝔭).ball 0 Unit).mapSup ((m : 𝓞 (AlgebraicClosure K)) • 1) ((A.lattices 𝔭).ball n Unit) =
      (A.lattices 𝔭).ball (𝔭.ord (m : K)) Unit := by
  classical
  let s := insert 𝔭 (primeSupport (m : 𝓞 K))
  have price {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
      ∑ 𝔮 ∈ s, w 𝔮 * coker (A.lattices 𝔮).place m n ≤ 2 * Real.log 2 + Real.log m := by
    let t : Matrix Unit Unit (𝓞 K) := (m : 𝓞 K) • 1
    have maps (R : Type) [CommRing R] [Algebra (𝓞 K) R] : t.mapAlgebraMap R = (m : R) • 1 :=
      Matrix.ext fun _ _ => by simp [t]
    have index : A.lattices.index s n t ⊤ = ∑ 𝔮 ∈ s, w 𝔮 * coker (A.lattices 𝔮).place m n :=
      Finset.sum_congr rfl fun 𝔮 _ => by
        have top : (A.lattices 𝔮).lattice (⊤ : A.M.Sub Unit) n = (A.lattices 𝔮).ball 0 Unit :=
          congr(($((A.lattices 𝔮).toReduction.app_top)).1 n)
        rw [IntegralStructure.truncatedIndex, maps, maps, Sub.map_smul_of_isUnit (by simpa), Sub.map_one, top]
        simp [val_ball, coker]
    have size : t.hadamardSize ≤ Real.log 2 + Real.log m := by
      have one : (1 : ℝ) ≤ m := mod_cast Nat.one_le_iff_ne_zero.2 hm
      have : house (m : K) = m := by simpa using house_intCast (K := K) m
      rw [← Real.log_mul two_ne_zero (by positivity)]
      simpa [t, Matrix.hadamardSize, Matrix.rowNorm, this] using
        Real.log_le_log (by positivity) (by linarith : (m : ℝ) + 1 ≤ 2 * m)
    have top := A.degree.top_le Unit
    rw [Fintype.card_unit, Nat.cast_one] at top
    linarith [A.degree.infKer_add_le ⊤ A.degree.top_mem t s n,
      A.degree.nonneg _ (A.degree.isClosedUnderMatrices.infKer (t.mapAlgebraMap K) _ A.degree.top_mem)]
  filter_upwards [s.eventually_all.2 fun 𝔮 _ =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (𝔮.ord (m : K) : ℝ)] with n large
  have sum : ∑ 𝔮 ∈ s, w 𝔮 * coker (A.lattices 𝔮).place m n ≤ Real.log m := by
    by_contra! lt
    obtain ⟨k, hk⟩ := exists_lt_nsmul (sub_pos.2 lt) (2 * Real.log 2)
    have h := price (pow_ne_zero k hm) (k * n)
    push_cast at h
    replace h := (Finset.sum_le_sum fun 𝔮 _ => mul_le_mul_of_nonneg_left
      (coker_pow (A.lattices 𝔮).place m n k) 𝔮.normalizedLogNorm_pos.le).trans h
    simp only [mul_left_comm _ (k : ℝ), ← Finset.mul_sum, Real.log_pow, nsmul_eq_mul] at h hk
    linarith
  have inside (𝔮) (h : 𝔮 ∈ s) : ((A.lattices 𝔮).ball 0 Unit).mapSup ((m : 𝓞 (AlgebraicClosure K)) • 1)
      ((A.lattices 𝔮).ball n Unit) ≤ (A.lattices 𝔮).ball (𝔮.ord (m : K)) Unit :=
    Sub.mapSup_le_iff.2 ⟨by simpa only [map_natCast] using! (A.lattices 𝔮).isValuedBy.smul_mem m,
      ball_antitone (large 𝔮 h)⟩
  have orders : ∑ 𝔮 ∈ s, w 𝔮 * 𝔮.ord (m : K) = Real.log m := by
    simpa [HeightOneSpectrum.coe_nnord, meanLogAbs_natCast] using
      (meanLogAbs_eq_sum_of_subset (u := (m : 𝓞 K)) (Finset.subset_insert 𝔭 _)).symm
  have each (𝔮) (h : 𝔮 ∈ s) : w 𝔮 * 𝔮.ord (m : K) ≤ w 𝔮 * coker (A.lattices 𝔮).place m n :=
    mul_le_mul_of_nonneg_left (le_neg.1 (by simpa [val_ball] using val_mono (inside 𝔮 h))) 𝔮.normalizedLogNorm_pos.le
  have eq := (Finset.sum_eq_sum_iff_of_le each).1 ((Finset.sum_le_sum each).antisymm (orders ▸ sum)) 𝔭 (by simp [s])
  refine eq_of_le_of_val_le (inside 𝔭 (by simp [s])) ?_
  simp [val_ball, mul_left_cancel₀ 𝔭.normalizedLogNorm_pos.ne' eq, coker]

end Uses

end ProfileModel
