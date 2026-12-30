import Gln.GaussianModel.AllRanks.Chain.Blocks.Haar
import Gln.GaussianModel.AllRanks.Chain.Stabilizer

noncomputable section

namespace Grand.Chain.Blocks

open MeasureTheory Filter Topology 𝔸 Set

variable {n : ℕ}

variable (n) in
structure Block where
  H : AddSubgroup (Fin n → 𝔸)
  μ : Measure (Fin n → 𝔸)
  haar : IsHaar H μ
  map_smul {k : ℚ} : k ≠ 0 → μ.map (k • ·) = μ

theorem map_smul_transform {μ ν : Measure (Fin n → 𝔸)} (h : IsTransform μ ν) {k : ℚ} (z : k ≠ 0) (e : μ.map (k • ·) = μ) : ν.map (k • ·) = ν := by
  have c := (continuous_const_smul k).aemeasurable (μ := ν)
  refine Integrates.ext (fun φ => (integrable_map_measure φ.continuous.aestronglyMeasurable c).2 ((h.right _).congr (.of_forall (shrink_apply z φ)))) h.right fun φ => ?_
  simp only [integral_map c φ.continuous.aestronglyMeasurable, ← shrink_apply z, ← h.eq, mirror_shrink z]
  conv_lhs => rw [← e, integral_map (continuous_const_smul k).aemeasurable (Test.continuous _).aestronglyMeasurable]
  simp [shrink_apply, z]

namespace Block

def whole : Block n :=
  ⟨⊤, volume, ⟨isClosed_univ, inferInstance, Measure.measure_univ_ne_zero.1 (isOpen_univ.measure_ne_zero _ univ_nonempty), by simp, fun _ _ => map_add_left_eq_self ..⟩,
    fun z => map_smul_transform (μ := .dirac 0) ⟨fun _ => integrable_dirac (by simp), Test.integrable, by simp, by simp⟩ z (by simp)⟩

def dual (B : Block n) : Block n := ⟨_, _, B.haar.poisson.choose_spec.2, fun z => map_smul_transform B.haar.poisson.choose_spec.1 z (B.map_smul z)⟩

theorem transform (B : Block n) : IsTransform B.μ B.dual.μ := B.haar.poisson.choose_spec.1

end Block

variable (n) in
structure Steps where
  B : SimpleFunc ℝ (Block n)
  mono : Monotone fun r => (B r).H
  first : ∀ᶠ r in atBot, (B r).μ = .dirac 0
  last : ∀ᶠ r in atTop, (B r).μ = volume

namespace Steps

variable (T : Steps n) {s t : ℝ}

def green (s t : ℝ) : Measure (Fin n → 𝔸) := ∑ b ∈ T.B.range, volume.restrict (Ioc s t) (T.B ⁻¹' {b}) • b.μ

theorem green_apply (A) : T.green s t A = ∫⁻ r in Ioc s t, (T.B r).μ A :=
  .trans (by simp [green, SimpleFunc.map_lintegral, mul_comm]) ((T.B.map (·.μ A)).lintegral_eq_lintegral _).symm

theorem integrable (φ : Test (Fin n) ℝ) (s t) : Integrable φ (T.green s t) :=
  integrable_finsetSum_measure.2 fun b _ => (b.transform.left φ).smul_measure (measure_ne_top _ _)

theorem integral_green {f : (Fin n → 𝔸) → ℝ} (h : ∀ b : Block n, Integrable f b.μ) : ∫ x, f x ∂T.green s t = ∫ r in Ioc s t, ∫ x, f x ∂(T.B r).μ := by
  classical
  have e (r) : ∫ x, f x ∂(T.B r).μ = ∑ b ∈ T.B.range, (T.B ⁻¹' {b}).indicator (fun _ => ∫ x, f x ∂b.μ) r := by simp [indicator_apply]
  rw [green, integral_finsetSum_measure fun b _ => (h b).smul_measure (measure_ne_top _ _), funext e,
    integral_finsetSum _ fun b _ => (integrable_const _).indicator (T.B.measurableSet_fiber b)]
  simp only [integral_smul_measure, integral_indicator_const _ (T.B.measurableSet_fiber _), Measure.real]

theorem integrableOn (F : Block n → ℝ) (s t) : IntegrableOn (fun r => F (T.B r)) (Ioc s t) := (T.B.map F).integrable_of_isFiniteMeasure

def radii : Radii n where
  green := T.green
  add a b := Measure.ext fun A _ => by
    simp only [Measure.add_apply, green_apply, ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc a b]
  eq_zero l := by simp [green, l]
  pos {s t U} l o := by
    rw [green_apply, ← pos_iff_ne_zero, setLIntegral_pos_iff (by exact (T.B.map (·.μ U)).measurable), Function.support_eq_univ fun r => ((T.B r).haar.pos (zero_mem _) o).ne']
    simpa
  integrable := T.integrable
  continuous φ s := ((intervalIntegral.continuous_primitive (fun a b => ⟨T.integrableOn (∫ x, φ x ∂·.μ) a b, T.integrableOn (∫ x, φ x ∂·.μ) b a⟩) s).comp
    (continuous_id.max (continuous_const (y := s)))).congr fun t => by
      rw [T.integral_green (·.transform.left φ)]; obtain l | l := le_total s t <;> simp [l, intervalIntegral.integral_of_le]
  scale _ := .refl ℝ
  scale_mul _ _ _ := rfl
  map_smul {k} z s t := Measure.ext fun A m => by
    rw [Measure.map_apply (by fun_prop) m]; simp only [green_apply]; simp only [← Measure.map_apply (continuous_const_smul k).measurable m, Block.map_smul _ z]; rfl
  infinite {U} o := by
    obtain ⟨a, h⟩ := eventually_atBot.1 (T.first.and (eventually_le_atBot 0))
    refine top_unique (ENNReal.iSup_natCast ▸ iSup_le fun M => le_iSup_of_le (a - M) ?_)
    grw [green_apply, ← lintegral_mono_set (Ioc_subset_Ioc_right (h a le_rfl).2), setLIntegral_congr_fun measurableSet_Ioc fun r m => congrArg (· U) (h r m.2).1]
    simp [mem_of_mem_nhds o]

theorem le_stab : (T.B s).H ≤ T.radii.stab s := fun u m a b l => Measure.ext fun A i => by
  rw [Measure.map_apply (by fun_prop) i]; simp only [radii, green_apply]
  exact setLIntegral_congr_fun measurableSet_Ioc fun r k => (T.B r).haar.measure_add (T.mono (l.trans k.1.le) m) A

theorem ae_mem (s t) : ∀ᵐ x ∂T.green s t, x ∈ (T.B t).H :=
  (T.green_apply _).trans (setLIntegral_eq_zero measurableSet_Ioc fun r k => (T.B r).haar.ae_mem.mono fun _ m => T.mono k.2 m)

theorem stab_le (l : s < t) : T.radii.stab s ≤ (T.B t).H := fun u m => by
  have : NeZero (T.green s t) := ⟨Measure.measure_univ_ne_zero.1 (T.radii.pos l univ_mem)⟩
  have e : (T.green s t).map (u + ·) = T.green s t := m s t le_rfl
  obtain ⟨x, a, b⟩ := ((T.ae_mem s t).and (ae_of_ae_map (f := (u + ·)) (by fun_prop) (by rw [e]; exact T.ae_mem s t))).exists
  exact (add_mem_cancel_right a).1 b

theorem tempered : T.radii.Tempered := fun N z => by
  choose C p h using fun b : Block n => b.haar.bounded.lintegral_le z
  obtain ⟨a, first⟩ := eventually_atBot.1 T.first
  refine ⟨Fintype.card (Fin n) + 1, ∫ r in Ioc a 0, C (T.B r), fun φ l e s => ?_⟩
  refine (integral_mono_measure (T.radii.green_mono (min_le_left s a) le_rfl) (.of_forall fun _ => abs_nonneg _) (T.integrable φ _ _).abs).trans
    ((T.integral_green fun b => (b.transform.left φ).abs).trans_le ?_)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_left (min_le_right s a)) fun r m => by
    simp [first r (not_lt.1 fun k => m.2 ⟨k, m.1.2⟩), e], ← integral_mul_const]
  refine integral_mono (T.integrableOn (∫ x, |φ x| ∂·.μ) ..) ((T.integrableOn C ..).mul_const _) fun r => ?_
  have := h (T.B r) φ l
  rwa [← ofReal_integral_norm_eq_lintegral_enorm ((T.B r).transform.left φ), ENNReal.ofReal_le_ofReal_iff (mul_nonneg (p _).le (φ.seminorm_nonneg _))] at this

def side : Side n := ⟨T.radii, T.tempered, .inl fun s => .inr ⟨fun a => (T.ae_mem a s).mono fun _ m => T.le_stab m, 2, Nat.prime_two, le_rfl, fun _ _ => rfl⟩⟩

def dual : Steps n where
  B := (T.B.comp _ measurable_neg).map Block.dual
  mono _ _ l _ h u m := h u (T.mono (neg_le_neg l) m)
  first := (tendsto_neg_atBot_atTop.eventually T.last).mono fun r e =>
    (T.B (-r)).transform.right.ext (fun _ => integrable_dirac (by simp)) fun φ => by simp [← (Block.transform _).eq, e]
  last := (tendsto_neg_atTop_atBot.eventually T.first).mono fun r e => (T.B (-r)).transform.right.ext Test.integrable fun φ => by simp [← (Block.transform _).eq, e]

theorem integral_mirror {T T' : Steps n} (h : ∀ r, IsTransform (T.B (-r)).μ (T'.B r).μ) (φ : Test (Fin n) ℝ) (s t) :
    ∫ x, Test.mirror φ x ∂T.green s t = ∫ x, φ x ∂T'.green (-t) (-s) := by
  obtain l | l := le_total t s
  · simp [green, l]
  rw [T.integral_green (·.transform.left _), T'.integral_green (·.transform.left _), ← intervalIntegral.integral_of_le l,
    ← intervalIntegral.integral_of_le (neg_le_neg l), ← intervalIntegral.integral_comp_neg]
  simp only [← (h _).eq, neg_neg]

def chain (z : n ≠ 0) : Chain n :=
  ⟨T.side, T.dual.side, z, integral_mirror fun _ => Block.transform _, integral_mirror fun r => by simpa [dual] using (T.B r).transform.symm⟩

theorem z_chain (z : n ≠ 0) : (T.chain z).z = 0 := by
  have := (T.chain z).tendsto_upto_atBot (φ := shrink 2 (origin n) - origin n) (by simp [shrink_apply])
  simp only [map_sub, upto_shrink _ two_ne_zero, show ∀ s, (T.chain z).fwd.scale 2 s = s from fun _ => rfl, add_sub_cancel_left, origin_zero, one_mul,
    tendsto_const_nhds_iff] at this
  simp [Chain.z, this]

theorem val_chain (z : n ≠ 0) (φ : Exponent n) : (T.chain z).G φ.val = ∫ r, ∫ x, φ.val x ∂(T.B r).μ := by
  have := ((T.chain z).tendsto_upto_atTop φ.integral_eq).sub (((T.chain z).tendsto_upto_atBot φ.apply_zero).comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at this
  refine tendsto_nhds_unique_of_eventuallyEq this tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop 0, eventually_forall_ge_atTop.2 T.last, tendsto_neg_atTop_atBot.eventually_forall_le_atBot T.first] with s l a b
  refine ((T.chain z).upto_sub (by linarith) _).trans ((T.integral_green (·.transform.left _)).trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun r m => ?_))
  obtain k | k := not_and_or.1 m
  · simp [b r (not_lt.1 k)]
  · simp [a r (le_of_not_ge k)]

end Steps

end Grand.Chain.Blocks
