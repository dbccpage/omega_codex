import Gln.GaussianModel.ArthurParameters.BaseChange.Convolution
import Gln.GaussianModel.ArthurParameters.Arithmetic.InvariantMeasure

set_option backward.isDefEq.respectTransparency false
noncomputable section
set_option linter.unusedSectionVars false
namespace ArthurParameters.Change
open MeasureTheory Filter Topology Arithmetic
open scoped InnerProductSpace CompactlySupported Pointwise ENNReal

def kernel {A X M : Type} [SMul A X] [AddCommMonoid M] [TopologicalSpace M] (f : A → M) (x y : X) : M := ∑' b : {b : A // b • y = x}, f b

theorem tsum_eq_sub {J : Type} {f : J → ℝ} (h : f.support.Finite) : ∑' j, f j = (∑' j, ENNReal.ofReal (f j)).toReal - (∑' j, ENNReal.ofReal (-f j)).toReal := by
  rw [tsum_eq_sum (s := h.toFinset), tsum_eq_sum (s := h.toFinset), tsum_eq_sum (s := h.toFinset), ENNReal.toReal_sum, ENNReal.toReal_sum, ← Finset.sum_sub_distrib]
  all_goals simp +contextual [ENNReal.toReal_ofReal']

theorem integral_of_parts {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ} {p q : Ω → ℝ≥0∞} (e : ∀ x, F x = (p x).toReal - (q x).toReal)
    (hp : Measurable p) (hq : Measurable q) (a : ∫⁻ x, p x ∂μ ≠ ⊤) (b : ∫⁻ x, q x ∂μ ≠ ⊤) : ∫ x, F x ∂μ = (∫⁻ x, p x ∂μ).toReal - (∫⁻ x, q x ∂μ).toReal := by
  rw [funext e, integral_sub (integrable_toReal_of_lintegral_ne_top hp.aemeasurable a) (integrable_toReal_of_lintegral_ne_top hq.aemeasurable b),
    integral_toReal hp.aemeasurable (ae_lt_top hp a), integral_toReal hq.aemeasurable (ae_lt_top hq b)]

variable {A M : Type} [Group A] [AddCommMonoid M] [TopologicalSpace M] {Λ : Subgroup A}

theorem kernel_mk (f : A → M) (g h : A) : kernel f (g : A ⧸ Λ) h = ∑' γ : Λ, f (g * γ * h⁻¹) :=
  (Equiv.tsum_eq (((Equiv.mulLeft g).trans (.mulRight h⁻¹)).subtypeEquiv (p := (· ∈ Λ)) (q := (· • (h : A ⧸ Λ) = g)) (by simp [QuotientGroup.eq])) (f ·)).symm

theorem kernel_smul (f : A → M) (a : A) (x y : A ⧸ Λ) : kernel f (a • x) y = kernel (fun b => f (a * b)) x y := by
  induction x using QuotientGroup.induction_on; induction y using QuotientGroup.induction_on; simp [kernel_mk, mul_assoc]

theorem kernel_inv (f : A → M) (x y : A ⧸ Λ) : kernel (fun b => f b⁻¹) x y = kernel f y x :=
  Equiv.tsum_eq ((Equiv.inv A).subtypeEquiv (p := (· • y = x)) (q := (· • x = y)) fun _ => eq_comm.trans inv_smul_eq_iff.symm) (f ·)

theorem exists_of_kernel {f : A → M} {x y : A ⧸ Λ} (ne : kernel f x y ≠ 0) : ∃ b, f b ≠ 0 ∧ b • y = x := by
  contrapose! ne
  exact (tsum_congr fun b => not_not.1 fun h => ne _ h b.2).trans tsum_zero

variable [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A] [DiscreteTopology Λ] (f h : C_c(A, ℝ))

scoped instance instCountableSubtypeMemSubgroup : Countable Λ := countable_of_Lindelof_of_discrete
scoped instance instIsClosedCoeSubgroup : IsClosed (Λ : Set A) := Subgroup.isClosed_of_discreteTopology

variable (Λ) in
theorem finite_between {Y Z W : Set A} (p : IsCompact Y) (q : IsCompact Z) (r : IsCompact W) : {γ : Λ | ∃ g ∈ Y, ∃ h ∈ Z, g * γ * h⁻¹ ∈ W}.Finite :=
  ((IsClosed.isClosedEmbedding_subtypeVal (s := (Λ : Set A)) inferInstance).isCompact_preimage ((p.inv.mul r).mul q) :
    IsCompact (X := Λ) _).finite_of_discrete.subset fun γ ⟨g, a, h, b, c⟩ => ⟨_, Set.mul_mem_mul (Set.inv_mem_inv.2 a) c, h, b, by group⟩

theorem finite_kernel {Z : Set A} (k : IsCompact Z) (x y : A ⧸ Λ) : {b : {b : A // b • y = x} | b.1 ∈ Z}.Finite := by
  induction x using QuotientGroup.induction_on with | H g
  induction y using QuotientGroup.induction_on with | H h
  exact (((finite_between Λ (isCompact_singleton (x := g)) (isCompact_singleton (x := h)) k).image fun γ : Λ => g * γ * h⁻¹).preimage
    Subtype.val_injective.injOn).subset fun b m => ⟨⟨g⁻¹ * (b * h), QuotientGroup.eq.1 b.2.symm⟩, by simpa, by simp⟩

@[fun_prop] theorem continuous_kernel : Continuous fun p : (A ⧸ Λ) × A ⧸ Λ => kernel f p.1 p.2 := by
  rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
  refine continuous_iff_continuousAt.2 fun ⟨g, h⟩ => ?_
  obtain ⟨⟨Y, p, a⟩, Z, q, b⟩ := And.intro (exists_compact_mem_nhds g) (exists_compact_mem_nhds h)
  refine ContinuousAt.congr_of_eventuallyEq (f := fun x => ∑ γ ∈ (finite_between Λ p q f.2).toFinset, f (x.1 * γ * x.2⁻¹)) (by fun_prop) ?_
  filter_upwards [prod_mem_nhds a b] with x m
  exact (kernel_mk ..).trans (tsum_eq_sum fun γ no => image_eq_zero_of_notMem_tsupport fun k => no ((Set.Finite.mem_toFinset _).2 ⟨_, m.1, _, m.2, k⟩))

theorem kernel_eq_zero {x y : A ⧸ Λ} {Z} (m : y ∈ Z) (out : x ∉ tsupport f • (Z : Set (A ⧸ Λ))) : kernel f x y = 0 :=
  not_not.1 fun ne => let ⟨b, ne, e⟩ := exists_of_kernel ne; out ⟨b, subset_closure ne, y, m, e⟩

variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace (A ⧸ Λ)] [BorelSpace (A ⧸ Λ)] (μ : Measure (A ⧸ Λ)) [IsProbabilityMeasure μ]
  [SMulInvariantMeasure A _ μ] [(lift μ).IsMulRightInvariant]

scoped instance instIsInvInvariantOfIsHaarMeasureOfIsMulRightInvariant (ν : Measure A) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] : ν.IsInvInvariant := Maass.Adelic.AdelicHaarMeasure.invInvariant ν

theorem measurable_kernel {Ω : Type} [MeasurableSpace Ω] {F : Ω → A → ℝ≥0∞} {x y : Ω → A ⧸ Λ} (m : Measurable F.uncurry) (p : Measurable x) (q : Measurable y) :
    Measurable fun ω => kernel (F ω) (x ω) (y ω) := by
  have (ω : Ω) := kernel_mk (Λ := Λ) (F ω) (sec Λ (x ω)) (sec Λ (y ω))
  simp only [mk_sec] at this
  simp only [this]
  fun_prop

theorem lintegral_kernel {F : A → ℝ≥0∞} (m : Measurable F) (y) : ∫⁻ x, kernel F x y ∂μ = ∫⁻ g, F g ∂lift μ := by
  rw [← lintegral_mul_right_eq_self _ y.out⁻¹, lintegral_lift μ (by fun_prop)]
  simp [← mul_assoc, ← kernel_mk]

theorem integral_kernel {F : A → ℂ} (i : Integrable F (lift μ)) (y) : ∫ x, kernel F x y ∂μ = ∫ g, F g ∂lift μ := by
  have e (γ : Λ) : MeasurableEmbedding (sec Λ · * γ) := (measurableEmbedding_mulRight γ.1).comp measurableEmbedding_sec
  replace i := i.comp_mul_right y.out⁻¹
  rw [← integral_mul_right_eq_self _ y.out⁻¹, Arithmetic.lift, integral_sum_measure i]
  simp only [(e _).integral_map]
  rw [integral_tsum_of_summable_integral_norm]
  · simp [← mul_assoc, ← kernel_mk]
  · exact fun γ => (e γ).integrable_map_iff.1 (i.mono_measure (Measure.le_sum (fun γ : Λ => μ.map (sec Λ · * γ)) γ))
  · simpa only [(e _).integral_map] using (hasSum_integral_measure i.norm).summable

theorem memLp_kernel (x) : MemLp (fun y => (kernel f x y : ℝ) : _ → ℂ) 2 μ :=
  Continuous.memLp_of_hasCompactSupport (by fun_prop) (.intro (IsCompact.smul_set (reflect f).2 (isCompact_singleton (x := x))) fun y out =>
    Complex.ofReal_eq_zero.2 ((kernel_inv f y x).symm.trans (kernel_eq_zero (reflect f) (Set.mem_singleton x) out)))

def row (x : A ⧸ Λ) : Lp ℂ 2 μ := (memLp_kernel f μ x).toLp

theorem coe_row (x) : row f μ x =ᵐ[μ] fun y => (kernel f x y : ℝ) := MemLp.coeFn_toLp _

@[fun_prop] theorem continuous_row : Continuous (row f μ) := Metric.continuous_iff'.2 fun x ε pos => by
  obtain ⟨Z, k, m⟩ := exists_compact_mem_nhds x
  filter_upwards [m, (IsCompact.smul_set (reflect f).2 k).eventually_forall_of_forall_eventually (x₀ := x) (P := fun z y => |kernel f z y - kernel f x y| ≤ ε / 2)
    fun y _ => (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_le_const (half_pos pos)] with z mz near
  refine (dist_eq_norm _ _).trans_lt ((Lp.norm_le_of_ae_bound (half_pos pos).le ?_).trans_lt (by simpa [measureUnivNNReal]))
  filter_upwards [Lp.coeFn_sub (row f μ z) (row f μ x), coe_row f μ z, coe_row f μ x] with y a b c
  rw [a, Pi.sub_apply, b, c, ← Complex.ofReal_sub, Complex.norm_real]
  refine Classical.byCases (near y) fun out => ?_
  have (z) (m : z ∈ Z) := (kernel_inv f y z).symm.trans (kernel_eq_zero (reflect f) m out)
  simpa [this z mz, this x (mem_of_mem_nhds m)] using (half_pos pos).le

instance : IsCont (regular A μ) :=
  have : RegularSpace (A ⧸ Λ) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (A ⧸ Λ) := inferInstance
  have : SigmaCompactSpace (A ⧸ Λ) := inferInstance
  have : μ.InnerRegularCompactLTTop := inferInstance
  inferInstance

theorem inner_row (x) (φ : Lp ℂ 2 μ) : ⟪row f μ x, φ⟫_ℂ = ∫ g, f g • φ (g⁻¹ • x) ∂lift μ := by
  have m := (Lp.stronglyMeasurable φ).measurable
  obtain ⟨Z, k, sub⟩ : ∃ Z, IsCompact Z ∧ ∀ g, f g⁻¹ ≠ 0 → g ∈ Z := ⟨_, (reflect f).2, fun _ ne => subset_closure ne⟩
  rw [← integral_inv_eq_self, ← integral_kernel μ _ x, L2.inner_def]
  · refine integral_congr_ae ((coe_row f μ x).mono fun y e => ?_)
    simp only [e, ← kernel_inv f y x, RCLike.inner_apply', Complex.conj_ofReal]
    rw [kernel, Complex.ofReal_tsum, ← tsum_mul_right]
    exact tsum_congr fun b => by simp [b.2]
  have m : Measurable fun g : A => f g⁻¹ • φ (g⁻¹⁻¹ • x) := (reflect f).continuous.measurable.smul (m.comp (Continuous.measurable (by fun_prop)))
  refine ⟨m.aestronglyMeasurable, ((lintegral_kernel μ m.enorm x).symm.trans (lintegral_congr fun y => ?_)).trans_lt
    ((memLp_kernel ⟨⟨fun g => |f g|, by fun_prop⟩, f.2.abs⟩ μ x).integrable_mul (Lp.memLp φ)).2⟩
  change _ = ‖((kernel (fun g => |f g|) x y : ℝ) : ℂ) * φ y‖ₑ
  rw [← kernel_inv _ y x, ← Complex.real_smul, enorm_smul, kernel, kernel, Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_tsum_of_nonneg (by simp)
    (summable_of_hasFiniteSupport ((finite_kernel k y x).subset fun b ne => sub _ (by simpa using ne))), ← ENNReal.tsum_mul_right]
  exact tsum_congr fun b => by rw [enorm_smul, inv_inv, b.2, Real.enorm_eq_ofReal_abs]

theorem coe_conv (φ) : conv (regular A μ) (lift μ) f φ =ᵐ[μ] fun x => ⟪row f μ x, φ⟫_ℂ := by
  have m := (Lp.stronglyMeasurable φ).measurable
  have int (φ : Lp ℂ 2 μ) : Integrable φ μ := (Lp.memLp φ).integrable one_le_two
  have i : Integrable (fun p : A × A ⧸ Λ => f p.1 • φ (p.1⁻¹ • p.2)) ((lift μ).prod μ) :=
    ((MeasurePreserving.id (lift μ)).skew_product (g := fun g x => g⁻¹ • x) (by fun_prop)
      (.of_forall fun g => (measurePreserving_smul g⁻¹ μ).map_eq)).integrable_comp_of_integrable (f.integrable.smul_prod (int φ))
  simp only [inner_row]
  refine (int _).ae_eq_of_forall_setIntegral_eq _ _ i.integral_prod_right fun s hs lt => ?_
  rw [← L2.inner_indicatorConstLp_one hs lt.ne, inner_conv, ← integral_integral_swap (i.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))]
  simp only [L2.inner_indicatorConstLp_one, integral_smul, integral_congr_ae (coe_regular (Γ := A) _ φ).restrict]

variable {f h μ}

theorem row_eq {B} (e : conv (regular A μ) (lift μ) h = conv (regular A μ) (lift μ) f * B) (x φ) : ⟪row h μ x, φ⟫_ℂ = ⟪row f μ x, B φ⟫_ℂ :=
  have := isOpenPosMeasure μ
  congrFun (Measure.eq_of_ae_eq (g := fun x => ⟪row f μ x, B φ⟫_ℂ) ((coe_conv h μ φ).symm.trans (e ▸ coe_conv f μ _)) (by fun_prop) (by fun_prop)) x

theorem kernel_eq {B} (e : conv (regular A μ) (lift μ) h = conv (regular A μ) (lift μ) f * B * star (conv (regular A μ) (lift μ) f)) (x y) :
    (kernel h x y : ℝ) = ⟪row f μ x, B (row f μ y)⟫_ℂ := by
  have := isOpenPosMeasure μ
  have r : row h μ x = conv (regular A μ) (lift μ) f (star B (row f μ x)) := ext_inner_right ℂ fun φ => by
    rw [row_eq (e.trans (mul_assoc ..))]
    exact (B.adjoint_inner_left ..).symm.trans ((conv (regular A μ) (lift μ) f).adjoint_inner_right ..)
  have := congrFun (Measure.eq_of_ae_eq ((coe_row h μ x).symm.trans (r ▸ coe_conv f μ _)) (by fun_prop) (by fun_prop)) y
  rw [← Complex.conj_ofReal, this, inner_conj_symm]
  exact ContinuousLinearMap.adjoint_inner_left ..

variable (f μ) in
theorem exists_schmidt {Z : Set A} (k : IsCompact Z) : ∃ c : NNReal, ∀ y : A ⧸ Λ, ∫⁻ x in (· • y) '' Z, ENNReal.ofReal (‖row f μ x‖ ^ 2) ∂μ ≤ c := by
  obtain ⟨h, e⟩ : ∃ h : C_c(A, ℝ), ∀ x, kernel h x x = ‖row f μ x‖ ^ 2 := ⟨convolve (lift μ) f (reflect f), fun x =>
    Complex.ofReal_injective ((kernel_eq (f := f) (μ := μ) (B := 1) (by rw [conv_convolve, star_conv, mul_one]) x x).trans (by simp))⟩
  obtain ⟨c, le⟩ := h.2.exists_bound_of_continuous h.continuous
  have big := IsCompact.mul h.hasCompactSupport k
  refine ⟨(ENNReal.ofReal c * lift μ (tsupport h * Z)).toNNReal, fun y => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (by simp) big.measure_ne_top), ← lintegral_indicator_const big.measurableSet,
    ← lintegral_kernel μ (measurable_const.indicator big.measurableSet) y]
  refine (setLIntegral_mono' (k.image (by fun_prop)).measurableSet ?_).trans (setLIntegral_le_lintegral _ _)
  rintro _ ⟨z, m, rfl⟩
  rw [← e]
  refine (Real.ofReal_le_enorm _).trans (enorm_tsum_le_tsum_enorm.trans (le_trans (ENNReal.tsum_le_tsum fun b => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun b : {b : A // b • z • y = z • y} => ⟨b * z, (mul_smul ..).trans b.2⟩) (fun _ => by simp [Subtype.ext_iff]) _)))
  by_cases ne : h b = 0
  · simp [ne]
  rw [Set.indicator_of_mem (Set.mul_mem_mul (subset_tsupport _ ne) m), ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le _)

theorem IsSmooth.escapes {φ : ℕ → Lp ℂ 2 μ} (s : IsSmooth (regular A μ) φ) (null : IsNull φ) {c} (le : ∀ k, ‖φ k‖ ≤ c) {Z} (hZ : IsCompact Z) :
    Tendsto (fun k => eLpNorm (φ k) 2 (μ.restrict Z)) atTop (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε pos => by
  obtain ⟨δ, -, p, lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos pos.ne')
  obtain ⟨f, -, a, b, near⟩ := exists_bump (lift μ) (s δ (by simpa using p))
  obtain ⟨r, hr⟩ := hZ.exists_bound_of_continuousOn (continuous_row f μ).continuousOn
  have := (tendsto_lintegral_of_dominated_convergence (μ := μ.restrict Z) (F := fun k x => ‖⟪row f μ x, φ k⟫_ℂ‖ₑ ^ (2 : ℝ)) (f := 0) (fun _ => .ofReal (r * c) ^ (2 : ℝ))
    (fun k => Continuous.measurable (by fun_prop)) (fun k => ae_restrict_of_forall_mem hZ.measurableSet fun x m => by
      dsimp only; rw [← ofReal_norm]; gcongr
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hr x m) (le k) (norm_nonneg _) ((norm_nonneg _).trans (hr x m))))
    (by simp [ENNReal.mul_eq_top]) (.of_forall fun x => by simpa using (null _).enorm.ennrpow_const 2)).ennrpow_const 2⁻¹
  filter_upwards [this.eventually_le_const (u := ε / 2) (by simpa using pos.ne')] with k small
  have e : φ k =ᵐ[μ] (fun x => ⟪row f μ x, φ k⟫_ℂ) - ⇑(conv (regular A μ) (lift μ) f (φ k) - φ k) := by
    filter_upwards [coe_conv f μ (φ k), Lp.coeFn_sub (conv (regular A μ) (lift μ) f (φ k)) (φ k)] with x a b
    simp only [Pi.sub_apply, b, a, sub_sub_cancel]
  rw [eLpNorm_congr_ae e.restrict, ← ε.add_halves]
  refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ ((eLpNorm_restrict_le ..).trans (le_trans ?_ lt.le)))
  · rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) (Continuous.aestronglyMeasurable (by fun_prop)), one_div]
  rw [← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_conv_sub a b fun g ne => near g ne k)

end ArthurParameters.Change
