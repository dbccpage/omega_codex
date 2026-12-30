import Mathlib
open MeasureTheory Measure Filter Topology Set
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace ArtinSoluble.X.A12.Weil
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (Λ : Set G)

def Sat (s : Set G) : Prop := ∀ l ∈ Λ, ∀ x, l * x ∈ s ↔ x ∈ s
def IsRightInvariantOnQuotient (M : Measure G) (g : G) : Prop := ∀ s, MeasurableSet s → Sat Λ s → M ((· * g) ⁻¹' s) = M s
def LocFin (M : Measure G) : Prop := ∃ U, IsOpen U ∧ U.Nonempty ∧ Sat Λ U ∧ M U < ⊤
abbrev Cos := Quot fun x y : G => ∃ l ∈ Λ, x = l * y
def cls : G → Cos Λ := Quot.mk _
theorem measurable_cls : Measurable (cls Λ) := measurable_quot_mk
theorem sat_preimage (s) : Sat Λ (cls Λ ⁻¹' s) := fun l hl x => by
  rw [mem_preimage, show cls Λ (l * x) = cls Λ x from Quot.sound ⟨l, hl, rfl⟩]; rfl

variable {Λ}
theorem Sat.right {s} (h : Sat Λ s) (g : G) : Sat Λ ((· * g) ⁻¹' s) := fun l hl x => by simp only [mem_preimage, mul_assoc, h l hl]

theorem descend {Y : Type} [MeasurableSpace Y] {f : G → Y} (m : Measurable f) (h : ∀ l ∈ Λ, ∀ x, f (l * x) = f x) :
    ∃ F : Cos Λ → Y, Measurable F ∧ ∀ x, F (cls Λ x) = f x :=
  ⟨Quot.lift f (by rintro _ y ⟨l, hl, rfl⟩; exact h l hl y), fun _ hs => m hs, fun _ => rfl⟩

theorem LocFin.sigmaFinite {M : Measure G} (h : LocFin Λ M) (i : ∀ g, IsRightInvariantOnQuotient Λ M g) : SigmaFinite (M.map (cls Λ)) := by
  obtain ⟨U, o, ⟨u, hu⟩, s, f⟩ := h
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq G
  choose F m e using fun n => descend (Λ := Λ) (f := fun x => x * a n ∈ U) (o.measurableSet.mem.comp (measurable_mul_const _))
    fun l hl x => propext (s.right _ l hl x)
  refine ⟨⟨⟨fun n => {x | F n x}, fun _ => trivial, fun n => ?_, iUnion_eq_univ_iff.2 (Quot.ind fun x => ?_)⟩⟩⟩
  · rw [map_apply (measurable_cls Λ) (m n).setOf]
    exact ((congrArg M (Set.ext fun x => (e n x).to_iff)).trans (i (a n) U o.measurableSet s)).trans_lt f
  · obtain ⟨n, hn⟩ := ha.exists_mem_open (o.preimage (continuous_const_mul x)) ⟨x⁻¹ * u, by simpa⟩
    exact ⟨n, (e n x).mpr hn⟩

theorem unique {M M' : Measure G} [SFinite M] [SFinite M'] (i : ∀ g, IsRightInvariantOnQuotient Λ M g) (i' : ∀ g, IsRightInvariantOnQuotient Λ M' g) (f : LocFin Λ M) (f' : LocFin Λ M')
    (ne : M' ≠ 0) : ∃ c : ℝ≥0∞, M.map (cls Λ) = c • M'.map (cls Λ) := by
  obtain ⟨μ, _⟩ : ∃ μ : Measure G, μ.IsHaarMeasure := ⟨haar, inferInstance⟩
  have := f.sigmaFinite i
  have := f'.sigmaFinite i'
  have mq := measurable_cls Λ
  have ac : M.map (cls Λ) ≪ M'.map (cls Λ) := .mk fun s hs z => by
    have key (M : Measure G) [SFinite M] (i : ∀ g, IsRightInvariantOnQuotient Λ M g) : M.map (cls Λ) s * μ univ = μ (cls Λ ⁻¹' s) * M univ := by
      have m := measurable_mul (mq hs)
      rw [map_apply mq hs, ← lintegral_const, ← lintegral_const]
      exact (lintegral_congr fun g => (i g _ (mq hs) (sat_preimage Λ s)).symm).trans <|
        ((prod_apply_symm m).symm.trans (prod_apply (μ := M) (ν := μ) m)).trans <| lintegral_congr fun x => measure_preimage_mul μ x (cls Λ ⁻¹' s)
    have : μ (cls Λ ⁻¹' s) = 0 := by simpa [z, ne] using key M' i'
    simpa [this, NeZero.ne μ] using key M i
  set r := (M.map (cls Λ)).rnDeriv (M'.map (cls Λ))
  have mr : Measurable r := measurable_rnDeriv _ _
  have m := mr.comp mq
  choose ρ mρ eρ using fun g : G => descend (Λ := Λ) (f := fun x => cls Λ (x * g)) (mq.comp (measurable_mul_const g))
    fun l hl x => Quot.sound ⟨l, hl, mul_assoc ..⟩
  have h1 (g : G) : ∀ᵐ x ∂M', r (cls Λ (x * g)) = r (cls Λ x) := by
    have li (g : G) : ∀ x, ρ g⁻¹ (ρ g x) = x := Quot.ind fun x => by change ρ _ (ρ _ (cls Λ x)) = cls Λ x; simp [eρ]
    have emb : MeasurableEmbedding (ρ g) :=
      MeasurableEquiv.measurableEmbedding ⟨⟨ρ g, ρ g⁻¹, li g, fun x => by simpa using li g⁻¹ x⟩, mρ _, mρ _⟩
    have inv {M : Measure G} (i : IsRightInvariantOnQuotient Λ M g) : (M.map (cls Λ)).map (ρ g) = M.map (cls Λ) := Measure.ext fun s hs => by
      rw [map_apply (mρ g) hs, map_apply mq (mρ g hs), map_apply mq hs, ← i _ (mq hs) (sat_preimage Λ s)]
      simp only [preimage_preimage, eρ]
    have := emb.rnDeriv_map (M.map (cls Λ)) (M'.map (cls Λ))
    rw [inv (i g), inv (i' g)] at this
    simpa only [eρ] using ae_of_ae_map mq.aemeasurable this
  have h2 : ∀ᵐ x ∂M', ∀ᵐ g ∂μ, r (cls Λ (x * g)) = r (cls Λ x) :=
    (ae_ae_comm (p := fun x g => r (cls Λ (x * g)) = r (cls Λ x)) (measurableSet_eq_fun (m.comp measurable_mul) (m.comp measurable_fst))).2 (.of_forall h1)
  have h3 : ∀ᵐ g ∂μ, ∀ᵐ x ∂M', r (cls Λ g) = r (cls Λ x) :=
    (ae_ae_comm (p := fun g x => r (cls Λ g) = r (cls Λ x)) (measurableSet_eq_fun (m.comp measurable_fst) (m.comp measurable_snd))).2
      (h2.mono fun x h => (eventually_mul_left_iff μ x (p := fun g => r (cls Λ g) = r (cls Λ x))).1 h)
  obtain ⟨g, hg⟩ := h3.exists
  refine ⟨r (cls Λ g), (withDensity_rnDeriv_eq _ _ ac).symm.trans (Eq.trans (withDensity_congr_ae ?_) (withDensity_const _))⟩
  exact (ae_map_iff mq.aemeasurable (measurableSet_eq_fun mr measurable_const)).2 (hg.mono fun _ => Eq.symm)

def Cut (ν : Measure G) (β : G → ℝ≥0) : Prop := Measurable β ∧ ∀ y, ∫⁻ h, β (h * y) ∂ν = 1

theorem Cut.weil {μ ν : Measure G} [SFinite μ] [SFinite ν] {β} (c : Cut ν β) (inv : ∀ᵐ h ∂ν, μ.map (h * ·) = μ) {u : G → ℝ≥0∞} (m : Measurable u) :
    ∫⁻ y, u y ∂μ = ∫⁻ y, β y * ∫⁻ h, u (h⁻¹ * y) ∂ν ∂μ := by
  have := c.1
  calc _ = ∫⁻ y, ∫⁻ h, β (h * y) * u y ∂ν ∂μ := lintegral_congr fun y => by rw [lintegral_mul_const _ (by fun_prop), c.2, one_mul]
    _ = ∫⁻ h, ∫⁻ y, β (h * y) * u y ∂μ ∂ν := lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
    _ = ∫⁻ h, ∫⁻ y, β y * u (h⁻¹ * y) ∂μ ∂ν := lintegral_congr_ae <| inv.mono fun h e => by
      simpa using MeasurePreserving.lintegral_comp ⟨measurable_const_mul h, e⟩ (f := fun y => β y * u (h⁻¹ * y)) (by fun_prop)
    _ = _ := (lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))).trans (lintegral_congr fun y => lintegral_const_mul _ (by fun_prop))

theorem stages {H : Subgroup G} (μ ν M m : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [SFinite ν] [ν.IsInvInvariant] [SFinite M]
    [IsFiniteMeasure m] (νH : ∀ᵐ h ∂ν, h ∈ H) (νr : ∀ h ∈ H, ν.map (· * h) = ν) (sub : Λ ⊆ H) (iM : ∀ g, IsRightInvariantOnQuotient Λ M g) (m0 : m ≠ 0)
    (mH : ∀ᵐ h ∂m, h ∈ H) (im : ∀ h ∈ H, IsRightInvariantOnQuotient Λ m h) {β₀} (c₀ : Cut ν β₀) (lf : LocFin (H : Set G) (μ.withDensity fun y => β₀ y)) :
    ∃ C : ℝ, ∀ (β : G → ℝ≥0) (f : G → ℂ), Measurable β → Continuous f → (∀ l ∈ Λ, ∀ x, f (l * x) = f x) → Integrable f M →
      (∀ y, ∫ x, f (x * y) ∂m ≠ 0 → ∫⁻ h, β (h * y) ∂ν = 1) → ∫ x, f x ∂M = C • ∫ y, β y • ∫ x, f (x * y) ∂m ∂μ := by
  classical
  by_cases fM : LocFin Λ M
  swap
  · refine ⟨0, fun β f _ c i int _ => ?_⟩
    have z (x) : f x = 0 := by_contra fun z => fM ⟨{y | ‖f x‖ / 2 < ‖f y‖}, isOpen_lt continuous_const c.norm,
      ⟨x, half_lt_self (norm_pos_iff.2 z)⟩, fun l hl y => by simp [i l hl], int.measure_norm_gt_lt_top (half_pos (norm_pos_iff.2 z))⟩
    simp [z]
  let N (β : G → ℝ≥0) : Measure G := (m.prod (μ.withDensity fun y => β y)).map fun p => p.1 * p.2
  have mm {s : Set G} (hs : MeasurableSet s) : Measurable fun y => m ((· * y) ⁻¹' s) := measurable_measure_prodMk_right (measurable_mul hs)
  have eN {β s} (c : Cut ν β) (hs : MeasurableSet s) : N β s = ∫⁻ y, β y * m ((· * y) ⁻¹' s) ∂μ := by
    rw [map_apply measurable_mul hs, prod_apply_symm (measurable_mul hs)]
    exact lintegral_withDensity_eq_lintegral_mul _ c.1.coe_nnreal_ennreal (mm hs)
  have left : ∀ᵐ h ∂ν, μ.map (h * ·) = μ := .of_forall (map_mul_left_eq_self μ)
  have same {β s} (c : Cut ν β) (hs : MeasurableSet s) (sat : Sat Λ s) : N β s = N β₀ s := by
    have := c.1
    rw [eN c hs, eN c₀ hs, c₀.weil left (u := fun y => β y * m ((· * y) ⁻¹' s)) (c.1.coe_nnreal_ennreal.mul (mm hs))]
    refine lintegral_congr fun y => congrArg _ ?_
    rw [lintegral_inv_eq_self fun h => β (h * y) * m ((· * (h * y)) ⁻¹' s), ← one_mul (m _), ← c.2 y, ← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr_ae (νH.mono fun h hh => ?_)
    simp only [← im h hh _ (measurable_mul_const y hs) (sat.right y), preimage_preimage, mul_assoc]
  have iN (g) : IsRightInvariantOnQuotient Λ (N β₀) g := fun s hs sat => by
    have c : Cut ν fun y => β₀ (y * g) := ⟨c₀.1.comp (measurable_mul_const g), fun y => by simp only [mul_assoc, c₀.2]⟩
    rw [← same c (measurable_mul_const g hs) (sat.right g), eN c (measurable_mul_const g hs), eN c₀ hs]
    simp only [preimage_preimage, mul_assoc]
    exact lintegral_mul_right_eq_self (fun y => β₀ y * m ((· * y) ⁻¹' s)) g
  have eH {U} (hU : MeasurableSet U) (s : Sat (H : Set G) U) : N β₀ U = μ.withDensity (fun y => β₀ y) U * m univ := by
    rw [map_apply measurable_mul hU, Measure.prod_apply (measurable_mul hU), ← lintegral_const]
    exact lintegral_congr_ae (mH.mono fun h hh => congrArg _ (Set.ext (s h hh)))
  obtain ⟨U, o, ne, s, lt⟩ := lf
  obtain ⟨C, hC⟩ := unique iM iN fM ⟨U, o, ne, fun l hl => s l (sub hl), eH o.measurableSet s ▸ ENNReal.mul_lt_top lt (measure_lt_top _ _)⟩ fun z => by
    have h : μ.withDensity (fun y => β₀ y) = 0 := measure_univ_eq_zero.1 <|
      (mul_eq_zero.1 ((eH .univ fun _ _ _ => Iff.rfl).symm.trans (measure_univ_eq_zero.2 z))).resolve_right (measure_univ_ne_zero.2 m0)
    have := (c₀.weil left (u := fun _ => 1) measurable_const).trans <| lintegral_eq_zero_of_ae_eq_zero <|
      ((withDensity_eq_zero_iff c₀.1.coe_nnreal_ennreal.aemeasurable).1 h).mono fun y hy => mul_eq_zero_of_left hy _
    simp [NeZero.ne μ] at this
  refine ⟨C.toReal, fun β f mβ cf inv int cut => ?_⟩
  let β' (y) := if ∫⁻ h, β (h * y) ∂ν = 1 then β y else β₀ y
  have c : Cut ν β' := by
    refine ⟨Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) mβ c₀.1, fun y => ?_⟩
    have e : ∀ᵐ k ∂ν, ∫⁻ h, β (h * (k * y)) ∂ν = ∫⁻ h, β (h * y) ∂ν := νH.mono fun k hk => by
      simpa only [mul_assoc] using MeasurePreserving.lintegral_comp ⟨measurable_mul_const k, νr k hk⟩ (f := fun h => β (h * y)) (by fun_prop)
    by_cases h : ∫⁻ h, β (h * y) ∂ν = 1
    · exact (lintegral_congr_ae (e.mono fun k e => by simp only [β', e, if_pos h])).trans h
    · exact (lintegral_congr_ae (e.mono fun k e => by simp only [β', e, if_neg h])).trans (c₀.2 y)
  have mq := measurable_cls Λ
  rw [show (N β₀).map (cls Λ) = (N β').map (cls Λ) from Measure.ext fun s hs => by
    rw [map_apply mq hs, map_apply mq hs, same c (mq hs) (sat_preimage Λ s)]] at hC
  obtain ⟨F, mF, eF⟩ := descend cf.measurable inv
  obtain rfl : (fun x => F (cls Λ x)) = f := funext eF
  rw [← integral_map mq.aemeasurable mF.aestronglyMeasurable, hC, integral_smul_measure]
  by_cases C0 : C.toReal = 0
  · simp [C0]
  have int := (integrable_map_measure mF.aestronglyMeasurable mq.aemeasurable).2 int
  rw [hC, integrable_smul_measure (ENNReal.toReal_ne_zero.1 C0).1 (ENNReal.toReal_ne_zero.1 C0).2] at int
  rw [Measure.map_map mq measurable_mul] at int ⊢
  rw [integral_map (mq.comp measurable_mul).aemeasurable mF.aestronglyMeasurable]
  refine congrArg _ ((integral_prod_symm _ (int.comp_measurable (mq.comp measurable_mul))).trans ?_)
  rw [integral_withDensity_eq_integral_smul c.1]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases h : ∫ x, F (cls Λ (x * y)) ∂m = 0
  · simp [h]
  · simp only [β', if_pos (cut y h), Function.comp]

def Haar (H : Subgroup G) (ν : Measure G) : Prop :=
  ν ≠ 0 ∧ IsFiniteMeasureOnCompacts ν ∧ ν (H : Set G)ᶜ = 0 ∧ ∀ h ∈ H, ν.map (h * ·) = ν ∧ ν.map (· * h) = ν

theorem Haar.exists_eq {H : Subgroup G} {ν} (h : Haar H ν) (cl : IsClosed (H : Set G)) :
    ∃ l : Measure H, l.IsHaarMeasure ∧ l.IsInvInvariant ∧ l.map Subtype.val = ν := by
  obtain ⟨ne, fin, sup, inv⟩ := h
  have : LocallyCompactSpace H := cl.locallyCompactSpace
  have : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  have emb : MeasurableEmbedding (Subtype.val : H → G) := .subtype_coe cl.measurableSet
  obtain ⟨l, rfl⟩ : ∃ l : Measure H, l.map Subtype.val = ν :=
    ⟨_, (emb.map_comap ν).trans (restrict_eq_self_of_ae_mem (Eventually.mono (p := (· ∈ H)) sup fun x hx => ⟨⟨x, hx⟩, rfl⟩))⟩
  have : l.IsMulLeftInvariant := ⟨fun h => emb.map_injective <| by
    rw [← (inv h h.2).1, Measure.map_map emb.measurable (measurable_const_mul _), Measure.map_map (measurable_const_mul _) emb.measurable]; rfl⟩
  have : l.IsMulRightInvariant := ⟨fun h => emb.map_injective <| by
    rw [← (inv h h.2).2, Measure.map_map emb.measurable (measurable_mul_const _), Measure.map_map (measurable_mul_const _) emb.measurable]; rfl⟩
  have : IsFiniteMeasureOnCompacts l := ⟨fun K hK => (le_map_apply_image emb.measurable.aemeasurable K).trans_lt (hK.image continuous_subtype_val).measure_lt_top⟩
  have : NeZero l := ⟨fun z => ne (by simp [z])⟩
  have : l.IsHaarMeasure := {}
  refine ⟨l, this, ⟨?_⟩, rfl⟩
  obtain ⟨c, e⟩ : ∃ c : ℝ≥0∞, l.inv = c • l := ⟨_, isMulLeftInvariant_eq_smul l.inv l⟩
  obtain ⟨K, hK, n⟩ := exists_compact_mem_nhds (1 : H)
  have h := congrArg (fun m : Measure H => m (K ∪ K⁻¹)) e
  simp only [Measure.inv_apply, union_inv, inv_inv, union_comm K⁻¹, Measure.smul_apply, smul_eq_mul] at h
  rw [e, (ENNReal.mul_eq_right (measure_pos_of_mem_nhds l (mem_of_superset n subset_union_left)).ne' (hK.union hK.inv).measure_ne_top).1 h.symm, one_smul]

theorem Haar.sup_center {A : Subgroup G} {α β} (h : Haar A α) (c : Cut α β) (cl : IsClosed ((A ⊔ .center G : Subgroup G) : Set G)) :
    ∃ ν, Haar (A ⊔ .center G) ν := by
  set H := A ⊔ .center G
  have := h.2.1
  have : LocallyCompactSpace H := cl.locallyCompactSpace
  have emb : MeasurableEmbedding (Subtype.val : H → G) := .subtype_coe cl.measurableSet
  obtain ⟨l, _⟩ : ∃ l : Measure H, l.IsHaarMeasure := ⟨haar, inferInstance⟩
  let ν := l.map Subtype.val
  have fin : IsFiniteMeasureOnCompacts ν := ⟨fun K hK =>
    (emb.map_apply l K).trans_lt (IsCompact.measure_lt_top (μ := l) (cl.isClosedEmbedding_subtypeVal.isCompact_preimage hK))⟩
  have sup : ∀ᵐ y ∂ν, y ∈ H := emb.ae_map_iff.2 (.of_forall fun x => x.2)
  have left (k) (hk : k ∈ H) : ν.map (k * ·) = ν := by
    refine Eq.trans ?_ (congrArg (Measure.map Subtype.val) (map_mul_left_eq_self l ⟨k, hk⟩))
    rw [Measure.map_map emb.measurable (measurable_const_mul _), Measure.map_map (measurable_const_mul _) emb.measurable]; rfl
  have right (a) (ha : a ∈ A) : ν.map (· * a) = ν := ext_of_lintegral _ fun u m => by
    have inv : ∀ᵐ k ∂α, ν.map (k * ·) = ν := Eventually.mono (p := (· ∈ A)) h.2.2.1 fun k hk => left k (Subgroup.mem_sup_left hk)
    rw [lintegral_map m (measurable_mul_const a), c.weil inv m, c.weil inv (u := fun y => u (y * a)) (by fun_prop)]
    refine lintegral_congr_ae (sup.mono fun y hy => congrArg (_ * ·) ?_)
    have : y * a⁻¹ * y⁻¹ ∈ A := by
      obtain ⟨b, hb, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hy
      rw [mul_assoc b, ← Subgroup.mem_center_iff.1 hz]
      simpa [mul_assoc] using mul_mem hb (mul_mem (inv_mem ha) (inv_mem hb))
    simpa [mul_assoc] using MeasurePreserving.lintegral_comp ⟨measurable_const_mul _, (h.2.2.2 _ this).1⟩ (f := fun k => u (k⁻¹ * y)) (by fun_prop)
  refine ⟨ν, (Measure.map_ne_zero_iff emb.measurable.aemeasurable).2 (NeZero.ne l), fin, sup, fun k hk => ⟨left k hk, ?_⟩⟩
  obtain ⟨a, ha, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hk
  conv_rhs => rw [← left z (Subgroup.mem_sup_right hz), ← right a ha, Measure.map_map (measurable_const_mul _) (measurable_mul_const _)]
  exact congrArg (ν.map ·) (funext fun x => (mul_assoc ..).symm.trans (Subgroup.mem_center_iff.1 hz _))

theorem rInv_restrict_slab {Γ : Subgroup G} [Countable Γ] {ν : Measure G} {D A : Set G} (fd : IsFundamentalDomain Γ D ν) (sub : (Γ : Set G) ⊆ Λ)
    (left : ∀ γ ∈ Γ, ν.map (γ * ·) = ν) (mA : MeasurableSet A) (sA : Sat (Γ : Set G) A) {g z : G} (hz : z ∈ Λ) (cz : ∀ x, z * x = x * z)
    (right : ν.map (· * (g * z)) = ν) (hA : ∀ x, x * (g * z) ∈ A ↔ x ∈ A) : IsRightInvariantOnQuotient Λ (ν.restrict (D ∩ A)) g := fun s hs sat => by
  have : SMulInvariantMeasure Γ G ν := ⟨fun γ t ht => MeasurePreserving.measure_preimage ⟨measurable_const_mul γ.1, left γ γ.2⟩ ht.nullMeasurableSet⟩
  have mp : MeasurePreserving (· * (g * z)) ν ν := ⟨measurable_mul_const _, right⟩
  have fd' : IsFundamentalDomain Γ ((· * (g * z)) ⁻¹' D) ν :=
    fd.preimage_of_equiv mp.quasiMeasurePreserving Function.bijective_id fun γ x => mul_assoc γ.1 x _
  rw [Measure.restrict_apply hs, Measure.restrict_apply (measurable_mul_const g hs), inter_comm D, ← inter_assoc, ← inter_assoc,
    fd.measure_set_eq fd' ((measurable_mul_const g hs).inter mA) fun γ => Set.ext fun x => and_congr (sat.right g γ (sub γ.2) x) (sA γ γ.2 x),
    ← mp.measure_preimage ((hs.inter mA).nullMeasurableSet.inter fd.nullMeasurableSet)]
  refine congrArg ν (Set.ext fun x => and_congr_left' (and_congr ?_ (hA x).symm))
  change x * g ∈ s ↔ x * (g * z) ∈ s
  rw [← mul_assoc, ← cz, sat z hz]

end ArtinSoluble.X.A12.Weil
