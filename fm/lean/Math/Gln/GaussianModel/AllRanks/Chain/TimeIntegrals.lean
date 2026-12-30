import Gln.GaussianModel.AllRanks.Chain.Mass
import Gln.GaussianModel.AllRanks.Chain.RightDerivatives

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set

variable {n : ℕ} (c : Chain n) {φ ψ : Test (Fin n) ℝ} {a b s t τ x : ℝ} {F : ℝ → ℝ}

def before (M : ℕ) (τ : ℝ) (φ : Test (Fin n) ℝ) : ℝ := φ 0 * τ + ∫ t in Iic τ, (c.mass M t φ - φ 0)

def total (N : Window) (F : AtomicBall n N → ℝ) : ℝ :=
  ∫ t, ((c.times N.mod).indicator (fun t => F (c.ball N t)) t - (Iic 0).indicator (fun _ => F 0) t)

variable (N : Window) (M M' M'' : ℕ) [NeZero M] [NeZero M'] [NeZero M'']

theorem hasDerivWithinAt_radius (S : c.Atomic s) (h : Tendsto (fun r => (F r - F s) / (c.time M r - c.time M s)) (𝓝[>] s) (𝓝 x)) :
    HasDerivWithinAt (fun t => F (c.radius M t)) x (Ioi (c.time M s)) (c.time M s) := by
  have T := S.time_mem M
  have o : ∀ᶠ t in 𝓝 (c.time M s), t ∈ c.times M := (c.isOpen_times M).mem_nhds T
  refine (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi _) (lt_irrefl _)).2 ((h.comp (f := c.radius M) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)).congr' ?_)
  · simpa only [S.radius_time M] using (c.continuousAt_radius M T).tendsto.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_iff.2 (o.mono fun t m l => (S.radius_time M).ge.trans_lt (c.strictMonoOn_radius M T m l))
  · exact eventually_nhdsWithin_of_eventually_nhds (o.mono fun t m => by simp [slope_def_field, S.radius_time M, c.time_radius m])

theorem hasDerivAt_radius (S : c.Atomic s) (h : Tendsto (fun r => (F r - F s) / (c.time M r - c.time M s)) (𝓝[≠] s) (𝓝 x)) :
    HasDerivAt (fun t => F (c.radius M t)) x (c.time M s) := by
  have T := S.time_mem M
  have o : ∀ᶠ t in 𝓝 (c.time M s), t ∈ c.times M := (c.isOpen_times M).mem_nhds T
  refine hasDerivAt_iff_tendsto_slope.2 ((h.comp (f := c.radius M) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)).congr' ?_)
  · simpa only [S.radius_time M] using (c.continuousAt_radius M T).tendsto.mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_iff.2 (o.mono fun t m l => ((c.strictMonoOn_radius M).injOn.ne m T l).trans_eq (S.radius_time M))
  · exact eventually_nhdsWithin_of_eventually_nhds (o.mono fun t m => by simp [slope_def_field, S.radius_time M, c.time_radius m])

theorem hasDerivWithinAt_upto (h : t ∈ c.times M) (φ) : HasDerivWithinAt (fun t => c.upto (c.radius M t) φ) (c.mass M t φ) (Ioi t) t := by
  obtain ⟨s, S, rfl⟩ := c.exists_time h
  exact c.hasDerivWithinAt_radius (F := (c.upto · φ)) M S (S.regular M φ)

theorem mass_of_notMem (h : t ∉ c.times M) (φ) : c.mass M t φ = 0 := by simp [mass_apply, c.measure_of_notMem M h]

theorem mass_nonneg_of_group (t) (p : ∀ ξ, (∀ u ∈ c.group M t, psi (ξ ⬝ᵥ u) = 1) → 0 ≤ Test.mirror φ ξ) : 0 ≤ c.mass M t φ := by
  by_cases h : t ∈ c.times M; swap
  · rw [c.mass_of_notMem M h]
  obtain ⟨s, S, rfl⟩ := c.exists_time h
  exact ge_of_tendsto (S.regular M φ) <| eventually_nhdsWithin_iff.2 <| S.eventually.mono fun r R l =>
    div_nonneg (sub_nonneg.2 (c.green_nonneg (S.group_time M ▸ p) (le_of_lt l))) (sub_pos.2 ((c.timed M).mono S R l)).le

theorem mass_nonneg_of_mirror (t) (h : ∀ ξ, 0 ≤ Test.mirror φ ξ) : 0 ≤ c.mass M t φ := c.mass_nonneg_of_group M t fun ξ _ => h ξ

theorem mass_nonneg_of_sharp (_s : c.z = 0) (t) (p : ∀ ξ, (∀ u ∈ c.group M t, psi (ξ ⬝ᵥ u) = 1) → 0 ≤ Test.mirror φ ξ) : 0 ≤ c.mass M t φ :=
  c.mass_nonneg_of_group M t p

theorem mass_congr (e : Test.mirror φ = Test.mirror ψ) (t) : c.mass M t φ = c.mass M t ψ :=
  le_antisymm (by simpa using c.mass_nonneg_of_mirror (φ := ψ - φ) M t (by simp [e])) (by simpa using c.mass_nonneg_of_mirror (φ := φ - ψ) M t (by simp [e]))

theorem map_neg_measure (t) : (c.measure M t).map (-·) = c.measure M t := by
  have z : (-1 : ℚ) ≠ 0 := by simp
  simpa only [scalarGL_mulVec, neg_one_smul] using (Integrates.map_mulVec (c.integrable M t) (scalarGL z)).ext (c.integrable M t) fun φ =>
    (integral_map_mulVec _ φ).trans (c.mass_congr M (mirror_of_neg fun x => by rw [scalarGL_smul, shrink_apply z, neg_one_smul]) t)

theorem measurable_mass (φ) : Measurable fun t => c.mass M t φ := by
  convert (measurable_derivWithin_Ioi fun t => c.upto (c.radius M t) φ).indicator (c.isOpen_times M).measurableSet with t
  by_cases h : t ∈ c.times M
  · rw [indicator_of_mem h, (c.hasDerivWithinAt_upto M h φ).derivWithin (uniqueDiffWithinAt_Ioi t)]
  · rw [indicator_of_notMem h, c.mass_of_notMem M h]

theorem exists_variation (z : φ 0 = 0) : ∃ V : ℝ → ℝ, Monotone V ∧ (∀ s, 0 ≤ V s) ∧ ∀ a b, a ≤ b → |c.upto b φ - c.upto a φ| ≤ V b - V a := by
  have k (a b) (l : a ≤ b) : |c.upto b φ - c.upto a φ| ≤ (∫ x, |φ x| ∂c.fwd.early b) - ∫ x, |φ x| ∂c.fwd.early a := by
    rw [c.upto_sub l, ← c.fwd.early_add l, integral_add_measure (c.fwd.integrable_early z a).abs (c.fwd.integrable ..).abs, add_sub_cancel_left]
    exact abs_integral_le_integral_abs
  exact ⟨_, fun a b l => sub_nonneg.1 ((abs_nonneg _).trans (k a b l)), fun _ => by positivity, k⟩

theorem integrableOn_Ioi (τ) (h : ∫ x, φ x = 0) : IntegrableOn (fun t => c.mass M t φ) (Ioi τ) := by
  obtain ⟨V, m, p, v⟩ := c.mirror.exists_variation (φ := Test.mirror φ) (by simpa)
  have r := (c.strictMonoOn_radius M).monotoneOn
  refine (Slope.integrableOn (V := fun t => -V (-c.radius M t)) (A := -V (-c.radius M τ)) (B := 0) ((c.isOpen_times M).inter (isOpen_Ioi (a := τ)))
    ((c.isLowerSet_times M).ordConnected.inter ordConnected_Ioi) (fun t T => c.hasDerivWithinAt_upto M T.1 φ) (fun a A b B l => ?_) fun t T =>
    ⟨neg_le_neg (m (neg_le_neg (r (c.isLowerSet_times M (le_of_lt T.2) T.1) T.1 (le_of_lt T.2)))), neg_nonpos.2 (p _)⟩).of_forall_sdiff_eq_zero measurableSet_Ioi
    fun t T => c.mass_of_notMem M (fun a => T.2 ⟨a, T.1⟩) φ
  convert v _ _ (neg_le_neg (r A.1 B.1 l)) using 1
  · simp only [eq_sub_of_add_eq' (c.upto_add_mirror _ φ), sub_sub_sub_cancel_left]
  · ring

theorem integrableOn_Iic (h : τ ∈ c.times M) (φ) : IntegrableOn (fun t => c.mass M t φ - φ 0) (Iic τ) := by
  have key {τ} (h : τ ∈ c.times M) (φ : Test (Fin n) ℝ) (z : φ 0 = 0) : IntegrableOn (fun t => c.mass M t φ) (Iic τ) := by
    obtain ⟨V, m, p, v⟩ := c.exists_variation z
    have r := (c.strictMonoOn_radius M).monotoneOn
    have T {t} (l : t ∈ Iio τ) := c.isLowerSet_times M (le_of_lt l) h
    exact (integrableOn_Iic_iff_integrableOn_Iio enorm_ne_top).2 <| Slope.integrableOn (V := fun t => V (c.radius M t)) isOpen_Iio ordConnected_Iio
      (fun t l => c.hasDerivWithinAt_upto M (T l) φ) (fun a A b B l => v _ _ (r (T A) (T B) l)) fun t l => ⟨p _, m (r (T l) h (le_of_lt l))⟩
  obtain ⟨e, i⟩ : ∃ e, IntegrableOn (fun t => c.mass M t (origin n) - 1) (Iic e) := by
    obtain k | ⟨_, b, k⟩ := c.sharp_or_blurred; swap
    · obtain ⟨β, o, i⟩ := k.2.choose_spec.exists_integrableOn
      refine ⟨0, (i.add (key ((c.times_of_z_pos M k.1).ge trivial) (origin n - β) (by simp [o]))).congr_fun (fun t _ => ?_) measurableSet_Iic⟩
      simp [← k.measure_eq M, ← mass_apply]
    obtain ⟨e, g⟩ := eventually_atBot.1 ((c.eventually_mem_times M).and
      ((c.tendsto_radius M).eventually (c.eventually_mem_box hasCompactSupport_origin (NeZero.ne (M : ℚ)))))
    refine ⟨e, integrableOn_zero.congr_fun (fun t l => (sub_eq_zero.2 ?_).symm) measurableSet_Iic⟩
    obtain ⟨T, g⟩ := g t l
    rw [← c.measure_zeroAtom M T, c.measure_box M k.z_eq_zero T, ← integral_indicator_one (isCompact_box ..).measurableSet]
    refine integral_congr_ae ((c.ae_mem_group M k.z_eq_zero t).mono fun x m => ?_)
    by_cases i : x ∈ box 0 M
    · rw [indicator_of_mem i]
      exact ((origin n).hasLevel.periodic (y := 0) (mem_box_zero.1 i).1 (by simpa using lattice_le_one i.2)).trans origin_zero
    · rw [indicator_of_notMem i]; exact image_eq_zero_of_notMem_tsupport (mt (g x (c.group_of_mem T ▸ m)) i)
  have o := (i.union (((c.integrableOn_Ioi M e (integral_origin c.dim_ne_zero)).mono_set (s := Ioc _ τ) Ioc_subset_Ioi_self).sub
    continuous_const.integrableOn_Ioc)).mono_set Iic_subset_Iic_union_Ioc
  exact ((key h (φ - φ 0 • origin n) (by simp)).add (o.const_mul (φ 0))).congr_fun (fun t _ => by simp; ring) measurableSet_Iic

theorem intervalIntegrable_mass (h : τ ∈ c.times M) (l : a ≤ τ) (φ) : IntervalIntegrable (fun t => c.mass M t φ) volume a τ := by
  simpa using ((intervalIntegrable_iff_integrableOn_Ioc_of_le l).2 ((c.integrableOn_Iic M h φ).mono_set Ioc_subset_Iic_self)).add (intervalIntegrable_const (c := φ 0))

theorem integral_mass (h : τ ∈ c.times M) (l : a ≤ τ) (φ) : ∫ t in a..τ, c.mass M t φ = c.upto (c.radius M τ) φ - c.upto (c.radius M a) φ :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun t => c.upto (c.radius M t) φ) l
    (fun _ m => ((c.continuous_upto φ).continuousAt.comp (c.continuousAt_radius M (c.isLowerSet_times M m.2 h))).continuousWithinAt)
    (fun _ m => c.hasDerivWithinAt_upto M (c.isLowerSet_times M m.2.le h) φ) (c.intervalIntegrable_mass M h l φ)

theorem before_eq_upto (h : τ ∈ c.times M) (φ) : c.before M τ φ = c.upto (c.radius M τ) φ := by
  have A := (((c.tendsto_upto_atBot (φ := φ - φ 0 • origin n) (by simp)).sub ((c.timed M).tendsto.const_mul (φ 0))).comp (c.tendsto_radius M)).const_sub
    (c.upto (c.radius M τ) φ)
  rw [mul_zero, sub_zero, sub_zero] at A
  refine tendsto_nhds_unique_of_eventuallyEq ((intervalIntegral_tendsto_integral_Iic τ (c.integrableOn_Iic M h φ) tendsto_id).const_add _) A
    ((eventually_le_atBot τ).mono fun a l => ?_)
  simp [intervalIntegral.integral_sub (c.intervalIntegrable_mass M h l φ) intervalIntegrable_const, c.integral_mass M h l, c.time_radius (c.isLowerSet_times M l h)]; ring

theorem G_eq (τ) (h : ∫ x, φ x = 0) : c.G φ = c.before M τ φ + (∫ t in Ioi τ, c.mass M t φ) + c.late φ := by
  obtain ⟨a, A, l⟩ := ((c.eventually_mem_times M).and (eventually_le_atBot τ)).exists
  have i := c.integrableOn_Ioi M a h
  have := (c.isLowerSet_times M).ordConnected
  have := (c.nonempty_times M).to_subtype
  have B := tendsto_setIntegral_of_monotone (s := fun t : c.times M => Ioc a t) (fun _ => measurableSet_Ioc) (fun _ _ l => Ioc_subset_Ioc_right l)
    (i.mono_set (iUnion_subset fun _ => Ioc_subset_Ioi_self))
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (iUnion_subset fun _ => Ioc_subset_Ioi_self) fun t m =>
    c.mass_of_notMem M (fun T => m.2 (mem_iUnion.2 ⟨⟨t, T⟩, m.1, le_rfl⟩)) φ] at B
  have C := tendsto_nhds_unique_of_eventuallyEq B ((c.tendsto_upto_G_sub_tailPart (fun t : c.times M => c.atomic_radius t.2) (fun s S =>
    (eventually_ge_atTop ⟨_, S.time_mem M⟩).mono fun t g => (S.radius_time M).ge.trans ((c.strictMonoOn_radius M).monotoneOn (S.time_mem M) t.2 g)) h).sub_const _)
    ((eventually_ge_atTop ⟨a, A⟩).mono fun t g => (intervalIntegral.integral_of_le g).symm.trans (c.integral_mass M t.2 g φ))
  have j := i.mono_set (s := Ioc _ τ) Ioc_subset_Ioi_self
  rw [← c.before_eq_upto M A, ← Ioc_union_Ioi_eq_Ioi l, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi j (c.integrableOn_Ioi M τ h), before] at C
  rw [before, ← Iic_union_Ioc_eq_Iic l, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc (c.integrableOn_Iic M A φ) (j.sub continuous_const.integrableOn_Ioc),
    integral_sub j continuous_const.integrableOn_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le l, smul_eq_mul]; linarith

def modulusChangeTime (M M' : ℕ) (t : ℝ) : ℝ := c.time M' (c.radius M t)

def speed (M M' : ℕ) (t : ℝ) : ℝ := (c.measure M t).real (zeroAtom n M')

theorem timeChange_mem_times (h : t ∈ c.times M) : c.modulusChangeTime M M' t ∈ c.times M' := (c.atomic_radius h).time_mem M'

theorem strictMonoOn_timeChange : StrictMonoOn (c.modulusChangeTime M M') (c.times M) := (c.timed M').mono.comp (c.strictMonoOn_radius M) fun _ => c.atomic_radius

theorem timeChange_self (h : t ∈ c.times M) : c.modulusChangeTime M M t = t := c.time_radius h

theorem radius_timeChange (h : t ∈ c.times M) : c.radius M' (c.modulusChangeTime M M' t) = c.radius M t := (c.atomic_radius h).radius_time M'

theorem timeChange_timeChange (h : t ∈ c.times M) : c.modulusChangeTime M' M'' (c.modulusChangeTime M M' t) = c.modulusChangeTime M M'' t := congrArg (c.time M'') (c.radius_timeChange M M' h)

theorem timeChange_eq_of_z_pos (h : 0 < c.z) (t) : c.modulusChangeTime M M' t = t := by
  obtain ⟨_, _, _, ρ, h⟩ := c.exists_isBlurred h
  conv_lhs => rw [← h.time_eq M t, modulusChangeTime, (h.atomic_iff.2 ⟨t, rfl⟩).radius_time M, h.time_eq]

theorem speed_of_z_pos (h : 0 < c.z) (t) : c.speed M M' t = 1 := by
  obtain ⟨_, b, k⟩ := c.exists_isBlurred h
  rw [speed, k.measure_eq, ← k.measure_eq M', c.measure_zeroAtom M' ((c.times_of_z_pos M' h).ge trivial)]

theorem group_timeChange (h : t ∈ c.times M) : c.group M' (c.modulusChangeTime M M' t) = c.group M t := ((c.atomic_radius h).group_time M').trans (c.group_of_mem h).symm

theorem before_timeChange (h : t ∈ c.times M) (φ) : c.before M' (c.modulusChangeTime M M' t) φ = c.before M t φ := by
  rw [c.before_eq_upto M h, c.before_eq_upto M' (c.timeChange_mem_times M M' h), c.radius_timeChange M M' h]

theorem exists_mass_ne_zero (h : t ∈ c.times M) : ∃ φ, c.mass M t φ ≠ 0 := not_forall.1 fun z => by
  simpa [Integrates.ext (ν := 0) (c.integrable M t) (fun _ => integrable_zero_measure) (by simpa using! z)] using c.measure_zeroAtom M h

theorem exists_speed (S : c.Atomic s) : (∀ φ, c.speed M M' (c.time M s) * c.mass M' (c.time M' s) φ = c.mass M (c.time M s) φ) ∧
    ∀ l, c.Regular l s → Tendsto (fun r => (c.time M' r - c.time M' s) / (c.time M r - c.time M s)) l (𝓝 (c.speed M M' (c.time M s))) := by
  obtain ⟨β, z⟩ := c.exists_mass_ne_zero M' (S.time_mem M')
  have key (l) (R : c.Regular l s) : Tendsto (fun r => (c.time M' r - c.time M' s) / (c.time M r - c.time M s)) l (𝓝 (c.mass M (c.time M s) β / c.mass M' (c.time M' s) β)) :=
    ((R M β).div (R M' β) z).congr' (((R M' β).eventually_ne z).mono fun r o => div_div_div_cancel_left' _ _ (div_ne_zero_iff.1 o).1)
  generalize c.mass M _ β / _ = κ at key
  have pos : ∀ᶠ r in 𝓝[>] s, ∀ (M : ℕ) [NeZero M], 0 < c.time M r - c.time M s :=
    eventually_nhdsWithin_iff.2 (S.eventually.mono fun r R l M _ => sub_pos.2 ((c.timed M).mono S R l))
  have e (φ) : κ * c.mass M' (c.time M' s) φ = c.mass M (c.time M s) φ := tendsto_nhds_unique_of_eventuallyEq ((key _ S.regular).mul (S.regular M' φ)) (S.regular M φ)
    (pos.mono fun r p => div_mul_div_cancel₀' (p M').ne' _ _)
  have p : 0 ≤ κ := ge_of_tendsto (key _ S.regular) (pos.mono fun r p => (div_pos (p M') (p M)).le)
  have : c.measure M (c.time M s) = ENNReal.ofReal κ • c.measure M' (c.time M' s) :=
    Integrates.ext (c.integrable _ _) (fun φ => (c.integrable _ _ φ).smul_measure ENNReal.ofReal_ne_top) fun φ => by simp [p, ← mass_apply, e]
  rw [speed, this, measureReal_ennreal_smul_apply, c.measure_zeroAtom M' (S.time_mem M'), ENNReal.toReal_ofReal p, mul_one]
  exact ⟨e, key⟩

theorem speed_mul_mass_timeChange (h : t ∈ c.times M) (φ) : c.speed M M' t * c.mass M' (c.modulusChangeTime M M' t) φ = c.mass M t φ := by
  simpa only [c.time_radius h] using! (c.exists_speed M M' (c.atomic_radius h)).1 φ

theorem speed_pos (h : t ∈ c.times M) : 0 < c.speed M M' t :=
  have ⟨φ, z⟩ := c.exists_mass_ne_zero M h; measureReal_nonneg.lt_of_ne' (left_ne_zero_of_mul ((c.speed_mul_mass_timeChange M M' h φ).trans_ne z))

theorem mem_tors_ball {a} (s : c.z = 0) (h : t ∈ c.times N.mod) : a ∈ (c.ball N t).tors ↔ (0, a) ∈ c.atoms N t := by
  have k := c.ball_of_sharp N s t ▸ AtomicBall.isSharp_sharp _
  obtain ⟨j, f, e⟩ := (c.ball N t).exists_frame
  rw [← c.points_ball N s h]; rw [← e] at k ⊢
  have z (b : f.tors) : f.addr (0, b) = (0, b.1) := Prod.ext (by simp [FramedBall.coord_eq_smul, ← Pi.zero_def]) (by simp [← Pi.zero_def])
  refine ⟨fun m => ⟨_, z ⟨a, m⟩⟩, fun ⟨(v, b), e⟩ => ?_⟩
  obtain rfl : v = 0 := funext fun i => by simpa [NeZero.ne N.den] using congrFun (k.injective_pos ((congrArg Prod.fst e).trans f.pos.map_zero.symm)) i
  exact (Prod.mk.inj ((z b).symm.trans e)).2 ▸ b.2

theorem speed_eq_card (h : t ∈ c.times N.mod) (dv : M ∣ N.mod) :
    c.speed N.mod M t = Nat.card {a // a ∈ (c.ball N t).tors ∧ N.lift a ∈ lattice (Fin n) M} := by
  classical
  obtain k | ⟨_, b, k⟩ := c.sharp_or_blurred; swap
  · rw [c.speed_of_z_pos _ M k.1, k.ball_eq, eq_comm, Nat.cast_eq_one, Nat.card_eq_one_iff_exists]
    exact ⟨⟨0, zero_mem _, by simp⟩, fun a => Subtype.ext a.2.1⟩
  have s := k.z_eq_zero
  have := Integrates.finite (c.integrable N.mod t)
  have K := isCompact_box (ι := Fin n) 0 M
  rw [speed, c.measure_box _ s h, ← integral_indicator_one K.measurableSet,
    ← (c.hasSum_of_fits N s h (fits_box dv) ((integrableOn_const K.measure_ne_top).integrable_indicator K.measurableSet)).tsum_eq,
    ← Function.Injective.tsum_eq (g := fun a : {a // a ∈ (c.ball N t).tors ∧ N.lift a ∈ lattice (Fin n) M} => (⟨(0, a), (c.mem_tors_ball N s h).1 a.2.1⟩ : c.atoms N t))
      (fun a b e => Subtype.ext (congrArg (·.1.2) e))]
  · rw [tsum_congr (g := fun _ => 1) fun a => indicator_of_mem (mem_box_zero.2 ⟨rfl, a.2.2⟩) _]; simp
  rintro ⟨⟨u, a⟩, m⟩ z
  obtain ⟨rfl : u = 0, l⟩ := mem_box_zero.1 (mem_of_indicator_ne_zero z)
  exact ⟨⟨a, (c.mem_tors_ball N s h).2 m, l⟩, rfl⟩

theorem modulusChangeTime_eq_integral (h : τ ∈ c.times M) :
    IntegrableOn (fun t => c.speed M M' t - 1) (Iic τ) ∧ c.modulusChangeTime M M' τ = τ + ∫ t in Iic τ, (c.speed M M' t - 1) := by
  obtain s | p := c.z_nonneg.eq_or_lt'; swap
  · simp [c.speed_of_z_pos M M' p, c.timeChange_eq_of_z_pos M M' p]
  have T {t} (l : t ≤ τ) := c.isLowerSet_times M l h
  have cont (a) : ContinuousOn (c.modulusChangeTime M M') (Icc a τ) := fun t m =>
    (((c.timed M').continuousAt (c.atomic_radius (T m.2))).comp (c.continuousAt_radius M (T m.2))).continuousWithinAt
  have d (a t) (m : t ∈ Ioo a τ) : HasDerivWithinAt (c.modulusChangeTime M M') (c.speed M M' t) (Ioi t) t := by
    obtain ⟨s, S, rfl⟩ := c.exists_time (T m.2.le)
    exact c.hasDerivWithinAt_radius M S ((c.exists_speed M M' S).2 _ S.regular)
  have loc (a) := intervalIntegral.integrableOn_deriv_right_of_nonneg (cont a) (d a) fun _ _ => measureReal_nonneg
  obtain ⟨e, one⟩ : ∃ e, ∀ t ≤ e, 0 = c.speed M M' t - 1 := eventually_atBot.1 <| by
    filter_upwards [c.eventually_mem_times M, (c.tendsto_radius M).eventually
      ((c.eventually_mem_box (isCompact_box 0 M) (NeZero.ne (M' : ℚ))).and (c.eventually_mem_box (isCompact_box 0 M') (NeZero.ne (M : ℚ))))] with t T k
    rw [eq_comm, sub_eq_zero, ← c.measure_zeroAtom M T, speed, c.measure_box M s T, c.measure_box M s T]
    exact measureReal_congr ((c.ae_mem_group M s t).mono fun x m => have m := c.group_of_mem T ▸ m; propext ⟨k.2 x m, k.1 x m⟩)
  have i : IntegrableOn (fun t => c.speed M M' t - 1) (Iic τ) :=
    ((integrableOn_zero.congr_fun one measurableSet_Iic).union ((loc e).sub continuous_const.integrableOn_Ioc)).mono_set Iic_subset_Iic_union_Ioc
  have A := (((c.timed M').tendsto.sub (c.timed M).tendsto).comp (c.tendsto_radius M)).const_sub (c.modulusChangeTime M M' τ)
  rw [sub_zero, sub_zero] at A
  refine ⟨i, tendsto_nhds_unique_of_eventuallyEq A ((intervalIntegral_tendsto_integral_Iic τ i tendsto_id).const_add _) ((eventually_le_atBot τ).mono fun a l => ?_)⟩
  simp [intervalIntegral.integral_sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le l).2 (loc a)) intervalIntegrable_const, modulusChangeTime, c.time_radius (T l),
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le l (cont a) (d a) ((intervalIntegrable_iff_integrableOn_Ioc_of_le l).2 (loc a))]; ring

theorem change_times (f : ℝ → ℝ) : ∫ t in c.times M', f t = ∫ t in c.times M, c.speed M M' t * f (c.modulusChangeTime M M' t) ∧
    (IntegrableOn f (c.times M') ↔ IntegrableOn (fun t => c.speed M M' t * f (c.modulusChangeTime M M' t)) (c.times M)) := by
  have e : c.modulusChangeTime M M' '' c.times M = c.times M' :=
    Set.ext fun t => ⟨fun ⟨_, h, e⟩ => e ▸ c.timeChange_mem_times M M' h, fun h => ⟨c.modulusChangeTime M' M t, c.timeChange_mem_times M' M h, by rw [c.timeChange_timeChange M' M M' h, c.timeChange_self M' h]⟩⟩
  simpa only [e, show ∀ t, |c.speed M M' t| = c.speed M M' t from fun _ => abs_of_nonneg measureReal_nonneg] using
    Slope.change (w := c.speed M M') (c.isOpen_times M).measurableSet (c.countable_not_regular.image (c.time M)) (c.strictMonoOn_timeChange M M').injOn (fun t m => by
      obtain ⟨s, S, rfl⟩ := c.exists_time m.1
      exact c.hasDerivAt_radius M S ((c.exists_speed M M' S).2 _ (by_contra fun no => m.2 ⟨s, ⟨S, no⟩, rfl⟩))) f

theorem integral_times (f : ℝ → ℝ) : ∫ t in c.times M', f t = ∫ t in c.times M, c.speed M M' t * f (c.modulusChangeTime M M' t) := (c.change_times M M' f).1

theorem integrableOn_times_iff (f : ℝ → ℝ) :
    IntegrableOn f (c.times M') ↔ IntegrableOn (fun t => c.speed M M' t * f (c.modulusChangeTime M M' t)) (c.times M) := (c.change_times M M' f).2

end Grand.Chain
