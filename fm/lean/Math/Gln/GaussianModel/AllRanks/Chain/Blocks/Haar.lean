import Gln.GaussianModel.AllRanks.Chain.Blocks.Bochner

noncomputable section

namespace Grand.Chain.Blocks

open MeasureTheory Filter Topology 𝔸 Set Matrix
open scoped ENNReal

section

variable {G G' : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

structure IsHaar (H : AddSubgroup G) (μ : Measure G) : Prop where
  isClosed : IsClosed (H : Set G)
  finite : IsFiniteMeasureOnCompacts μ
  ne_zero : μ ≠ 0
  ae_mem : ∀ᵐ x ∂μ, x ∈ H
  map_add : ∀ u ∈ H, μ.map (u + ·) = μ

variable [IsTopologicalAddGroup G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [AddCommGroup G'] [TopologicalSpace G'] [MeasurableSpace G'] [IsTopologicalAddGroup G'] [BorelSpace G'] [T2Space G']
  {H O : AddSubgroup G} {H' : AddSubgroup G'} {μ ν : Measure G} {u : G} {U : Set G}

theorem exists_isHaar (c : IsClosed (H : Set G)) : ∃ μ, IsHaar H μ := by
  have : LocallyCompactSpace H := c.locallyCompactSpace
  have : BorelSpace H := Subtype.borelSpace _
  have m : Measurable ((↑) : H → G) := measurable_subtype_coe
  refine ⟨(Measure.addHaar : Measure H).map Subtype.val, c, ⟨fun K k => ?_⟩, (Measure.map_ne_zero_iff m.aemeasurable).2 (NeZero.ne _),
    (ae_map_iff m.aemeasurable c.measurableSet).2 (.of_forall fun x : H => x.2), fun u a => ?_⟩
  · rw [Measure.map_apply m k.measurableSet]; exact IsCompact.measure_lt_top (α := H) (c.isClosedEmbedding_subtypeVal.isCompact_preimage k)
  · conv_rhs => rw [← map_add_left_eq_self Measure.addHaar (⟨u, a⟩ : H), Measure.map_map m (by fun_prop)]
    exact Measure.map_map (by fun_prop) m

namespace IsHaar

theorem lintegral_add (h : IsHaar H μ) (m : u ∈ H) (f : G → ℝ≥0∞) : ∫⁻ x, f (u + x) ∂μ = ∫⁻ x, f x ∂μ := by
  rw [← (measurableEmbedding_addLeft u).lintegral_map, h.map_add u m]

theorem integral_add (h : IsHaar H μ) (m : u ∈ H) (f : G → ℝ) : ∫ x, f (u + x) ∂μ = ∫ x, f x ∂μ := by
  rw [← (measurableEmbedding_addLeft u).integral_map, h.map_add u m]

theorem measure_add (h : IsHaar H μ) (m : u ∈ H) (U) : μ ((u + ·) ⁻¹' U) = μ U := by
  rw [← (measurableEmbedding_addLeft u).map_apply, h.map_add u m]

theorem pos (h : IsHaar H μ) (m : u ∈ H) (o : U ∈ 𝓝 u) : 0 < μ U := by
  obtain ⟨x, s⟩ := Measure.nonempty_support h.ne_zero
  rw [← h.measure_add (H.sub_mem m (Measure.support_subset_of_isClosed h.isClosed h.ae_mem s))]
  exact (Measure.mem_support_iff_forall x).1 s _ ((continuous_const.add continuous_id).tendsto' x u (sub_add_cancel ..) o)

theorem mem_of_ae (h : IsHaar H μ) (c : IsClosed U) (a : ∀ᵐ x ∂μ, x ∈ U) (m : u ∈ H) : u ∈ U :=
  not_not.1 fun n => (h.pos m (c.compl_mem_nhds n)).ne' a

theorem mul_eq (h : IsHaar H μ) (k : IsHaar H ν) {A B} (a : MeasurableSet A) (b : MeasurableSet B) : μ A * ν B = ν A * μ (-B) := by
  have := h.finite
  have := k.finite
  have mf := (measurable_one (α := ℝ≥0∞)).indicator a
  have mg := (measurable_one (α := ℝ≥0∞)).indicator b
  simp only [← lintegral_indicator_one a, ← lintegral_indicator_one b, ← lintegral_indicator_one b.neg]
  change _ = _ * ∫⁻ x, B.indicator 1 (-x) ∂μ
  generalize A.indicator (1 : G → ℝ≥0∞) = f, B.indicator (1 : G → ℝ≥0∞) = g at *
  calc _ = ∫⁻ y, ∫⁻ x, f (y + x) * g y ∂μ ∂ν := by
        rw [← lintegral_const_mul _ mg]
        exact lintegral_congr_ae (k.ae_mem.mono fun y m => by dsimp only; rw [lintegral_mul_const _ (by fun_prop), h.lintegral_add m])
    _ = ∫⁻ x, ∫⁻ y, f y * g (y - x) ∂ν ∂μ := (lintegral_lintegral_swap (by fun_prop)).trans <| lintegral_congr_ae <| h.ae_mem.mono fun x m => by
        simpa only [add_sub_cancel_right, add_comm x] using k.lintegral_add m fun y => f y * g (y - x)
    _ = _ := by
        rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_mul_const _ mf]
        exact lintegral_congr_ae (k.ae_mem.mono fun y m => by dsimp only; rw [lintegral_const_mul _ (by fun_prop), ← h.lintegral_add m]; simp)

theorem exists_eq_smul (h : IsHaar H μ) (k : IsHaar H ν) : ∃ c > 0, μ = ENNReal.ofReal c • ν := by
  have := h.finite
  have := k.finite
  obtain ⟨B, c, o⟩ := exists_compact_mem_nhds (0 : G)
  have p := (k.pos H.zero_mem o).ne'
  have t : μ (-B) / ν B ≠ ⊤ := ENNReal.div_ne_top c.neg.measure_ne_top p
  refine ⟨_, ENNReal.toReal_pos (ENNReal.div_ne_zero.2 ⟨(h.pos H.zero_mem (neg_mem_nhds_zero _ o)).ne', c.measure_ne_top⟩) t, Measure.ext fun A a => ?_⟩
  rw [ENNReal.ofReal_toReal t, Measure.smul_apply, smul_eq_mul, mul_comm, ← mul_div_assoc, ← h.mul_eq k a c.measurableSet,
    ENNReal.mul_div_cancel_right p c.measure_ne_top]

theorem isNegInvariant (h : IsHaar H μ) : μ.IsNegInvariant := by
  have := h.finite
  obtain ⟨A, c, o⟩ := exists_compact_mem_nhds (0 : G)
  refine ⟨Measure.ext fun B b => ?_⟩
  rw [Measure.neg_apply, ← ENNReal.mul_right_inj (h.pos H.zero_mem o).ne' c.measure_ne_top, h.mul_eq h c.measurableSet b]

theorem smul (h : IsHaar H μ) {c : ℝ} (p : 0 < c) : IsHaar H (ENNReal.ofReal c • μ) :=
  have := h.finite
  ⟨h.1, .smul _ (by simp), by simp [h.3, p], Measure.ae_smul_measure h.4 _, fun u m => by rw [Measure.map_smul _ (by fun_prop), h.5 u m]⟩

theorem restrict (h : IsHaar H μ) (c : IsClosed (O : Set G)) (p : μ O ≠ 0) : IsHaar (H ⊓ O) (μ.restrict O) := by
  have := h.finite
  refine ⟨h.1.inter c, inferInstance, mt Measure.restrict_eq_zero.1 p, (ae_restrict_of_ae h.4).and (ae_restrict_mem c.measurableSet), fun u m => ?_⟩
  conv_rhs => rw [← h.5 u m.1, Measure.restrict_map (by fun_prop) c.measurableSet]
  congr with x; exact (O.add_mem_cancel_left m.2).symm

theorem map (h : IsHaar H μ) (f : G →+ G') (c : Continuous f) (cl : IsClosed (H' : Set G')) (e : H.map f = H')
    (p : ∀ K, IsCompact K → ∃ L, IsCompact L ∧ ∀ x ∈ H, f x ∈ K → x ∈ L) : IsHaar H' (μ.map f) := by
  have := h.finite
  subst e
  refine ⟨cl, ⟨fun K k => ?_⟩, (Measure.map_ne_zero_iff c.aemeasurable).2 h.3,
    (ae_map_iff c.aemeasurable cl.measurableSet).2 (h.4.mono fun x m => ⟨x, m, rfl⟩), ?_⟩
  · obtain ⟨L, l, s⟩ := p K k
    rw [Measure.map_apply c.measurable k.measurableSet]
    exact (measure_mono_ae (h.4.mono s)).trans_lt l.measure_lt_top
  · rintro _ ⟨u, m, rfl⟩
    conv_rhs => rw [← h.5 u m]
    rw [Measure.map_map (by fun_prop) c.measurable, Measure.map_map c.measurable (by fun_prop)]
    simp only [Function.comp_def, f.map_add]

end IsHaar

end

variable {ι : Type} [Fintype ι] {H : AddSubgroup (ι → 𝔸)} {μ ν : Measure (ι → 𝔸)}

theorem IsHaar.bounded (h : IsHaar H μ) : Bounded μ := fun K c => by
  have := h.finite
  refine ⟨_, fun u => le_trans ?_ (ENNReal.ofReal_toReal ((c.add c.neg).measure_ne_top (μ := μ))).ge⟩
  by_cases z : μ ((u + ·) ⁻¹' K) = 0
  · simp [z]
  obtain ⟨x, a, m⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae z (ae_restrict_of_ae h.ae_mem)
  rw [← h.measure_add m]
  exact measure_mono fun y b => ⟨u + (x + y), b, -(u + x), neg_mem_neg.2 a, by dsimp only; abel⟩

theorem IsHaar.posDef (h : IsHaar H μ) : PosDef μ := fun f c k => by
  have := h.finite
  have := h.isNegInvariant
  let P (f : (ι → 𝔸) → ℝ) (v) := ∫ x, f (v - x) ∂μ
  have cP {f} (c : Continuous f) (k : HasCompactSupport f) : Continuous (P f) :=
    (k.continuous_convolution_right (μ := μ) (.mul ℝ ℝ) (locallyIntegrable_const 1) c).congr fun v => by simp [convolution, P]
  have inv (f g) (F : ℝ → ℝ) (v) : P (fun x => f x * F (P g x)) v = P f v * F (P g v) := by
    refine (integral_congr_ae (h.ae_mem.mono fun x m => ?_)).trans (integral_mul_const ..)
    simp only [P, sub_sub, h.integral_add m fun y => g (v - y)]
  have key {a b} (c : Continuous a) (k : HasCompactSupport a) (d : Continuous b) (l : HasCompactSupport b) :
      ∫ x, (∫ v, a (x + v) * b v) ∂μ = ∫ v, a v * P b v := by
    simp only [P, ← integral_const_mul]
    rw [← integral_integral_swap (μ := μ) (f := fun x v => a v * b (v - x))]
    · congr with x; rw [← integral_add_left_eq_self (fun v => a v * b (v - x)) x]; simp
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_support_subset_isCompact ((k.isCompact.add l.isCompact.neg).prod k) fun z m => ?_)
    have s := subset_tsupport a (left_ne_zero_of_mul m)
    exact ⟨⟨_, s, _, neg_mem_neg.2 (subset_tsupport b (right_ne_zero_of_mul m)), by simp⟩, s⟩
  have symm {a b} (c : Continuous a) (k : HasCompactSupport a) (d : Continuous b) (l : HasCompactSupport b) : ∫ v, a v * P b v = ∫ v, b v * P a v := by
    rw [← key c k d l, ← key d l c k, ← integral_neg_eq_self]
    congr with x; rw [← integral_add_left_eq_self _ x]; simp [mul_comm]
  obtain ⟨g, b⟩ := exists_bump k isOpen_univ (subset_univ _)
  have cg := cP g.continuous b.compact
  obtain ⟨δ, p, l⟩ := k.isCompact.exists_forall_le' (a := 0) cg.continuousOn fun v m => by
    have d : Continuous fun x => g (v - x) := by fun_prop
    exact (integral_pos_iff_support_of_nonneg (fun _ => b.1 _) (d.integrable_of_hasCompactSupport (b.compact.comp_homeomorph (.subLeft v)))).2
      (h.pos H.zero_mem (d.isOpen_support.mem_nhds (by simp [b.3 m])))
  have := symm (a := fun x => f x * P f x) (b := fun x => g x * (max (P g x) δ)⁻¹) (c.mul (cP c k)) k.mul_right
    (g.continuous.mul ((cg.max continuous_const).inv₀ fun _ => by positivity)) b.compact.mul_right
  simp only [inv g g fun t => (max t δ)⁻¹, inv f f fun t => t] at this
  refine (integral_nonneg fun v => mul_nonneg (mul_nonneg (b.1 v) (by positivity)) (mul_self_nonneg _)).trans_eq (this.symm.trans (.trans ?_ (key c k c k).symm))
  congr with v
  by_cases m : v ∈ tsupport f
  · rw [max_eq_left (l v m), mul_inv_cancel₀ (p.trans_le (l v m)).ne', mul_one]
  · simp [image_eq_zero_of_notMem_tsupport m]

def perp (H : AddSubgroup (ι → 𝔸)) : AddSubgroup (ι → 𝔸) where
  carrier := {ξ | ∀ u ∈ H, psi (ξ ⬝ᵥ u) = 1}
  zero_mem' := by simp
  add_mem' a b u m := by rw [add_dotProduct, AddChar.map_add_eq_mul, a u m, b u m, mul_one]
  neg_mem' a u m := by rw [neg_dotProduct, AddChar.map_neg_eq_inv, a u m, inv_one]

theorem isClosed_perp : IsClosed (perp H : Set (ι → 𝔸)) := by
  change IsClosed {ξ | ∀ u ∈ H, psi (ξ ⬝ᵥ u) = 1}
  simp only [ofPred_forall]; exact isClosed_biInter fun u _ => isClosed_eq (by fun_prop) continuous_const

theorem IsHaar.transform (h : IsHaar H μ) (t : IsTransform μ ν) : IsHaar (perp H) ν := by
  refine ⟨isClosed_perp, t.right.finite, fun e => h.ne_zero (t.left.ext (fun _ => integrable_zero_measure) fun φ => by simp [← t.eq', e]),
    mem_of_superset Measure.support_mem_ae fun ξ s u m => t.map_add_iff_support.1 (h.map_add u m) ξ s, fun ξ a => ?_⟩
  exact t.symm.map_add_iff.2 (h.ae_mem.mono fun u m => dotProduct_comm ξ u ▸ a u m)

theorem IsHaar.poisson (h : IsHaar H μ) : ∃ ν, IsTransform μ ν ∧ IsHaar (perp H) ν :=
  have := h.isNegInvariant
  (h.posDef.exists_transform h.bounded).imp fun _ t => ⟨t, h.transform t⟩

theorem perp_perp (c : IsClosed (H : Set (ι → 𝔸))) : perp (perp H) = H := by
  obtain ⟨μ, h⟩ := exists_isHaar c
  obtain ⟨ν, t, k⟩ := h.poisson
  have k := k.transform t.symm
  exact le_antisymm (fun _ => k.mem_of_ae c h.ae_mem) fun _ => h.mem_of_ae k.isClosed k.ae_mem

end Grand.Chain.Blocks
