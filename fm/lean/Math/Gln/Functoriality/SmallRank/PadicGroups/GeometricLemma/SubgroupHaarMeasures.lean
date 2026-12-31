import Gln.Functoriality.SmallRank.PadicGroups.GeometricLemma.CompactLifting
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
namespace SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

def IsCompactOpenIn (V J : Subgroup G) : Prop :=
  J ≤ V ∧ IsCompact (J : Set G) ∧ ∃ U ∈ nhds (1 : G), ∀ x ∈ U, x ∈ V → x ∈ J
def Big (V : Subgroup G) : Prop := ∀ C, IsCompact C → C ⊆ V → ∃ J, IsCompactOpenIn V J ∧ C ⊆ (J : Set G)
structure IsSubgroupHaarMeasure (V : Subgroup G) (ν : Measure G) : Prop where
  fin : IsFiniteMeasureOnCompacts ν
  left : ∀ v ∈ V, ν.map (v * ·) = ν
  right : ∀ v ∈ V, ν.map (· * v) = ν
  pos : ∀ J, IsCompactOpenIn V J → ν J ≠ 0
  conj : ∀ q, (∀ x, x ∈ V ↔ q⁻¹ * x * q ∈ V) → ∃ c : NNReal, ν.map (fun x => q⁻¹ * x * q) = c • ν

theorem big_of {V : Subgroup G} (hV : IsClosed (V : Set G))
    (h : ∀ C, IsCompact C → C ⊆ V → ∃ J : Subgroup G, J ≤ V ∧ IsCompact (J : Set G) ∧ C ⊆ (J : Set G)) :
    Big V := by
  intro C hC hCV
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨J, h1, h2, h3⟩ := h (C ∪ K ∩ V) (hC.union (hK.inter_right hV))
    (union_subset hCV inter_subset_right)
  exact ⟨J, ⟨h1, h2, K, hK1, fun x hx hx' => h3 (Or.inr ⟨hx, hx'⟩)⟩, fun x hx => h3 (Or.inl hx)⟩
theorem IsCompactOpenIn.inf {V J W : Subgroup G} (h : IsCompactOpenIn V J) (hW : IsClosed (W : Set G)) (hWV : W ≤ V) :
    IsCompactOpenIn W (J ⊓ W) := by
  obtain ⟨-, h2, U, hU, h3⟩ := h
  exact ⟨inf_le_right, h2.inter_right hW, U, hU, fun x hx hx' => ⟨h3 x hx (hWV hx'), hx'⟩⟩
theorem Big.sub {V W : Subgroup G} (h : Big V) (hW : IsClosed (W : Set G)) (hWV : W ≤ V) : Big W := by
  intro C hC hCW
  obtain ⟨J, h1, h2⟩ := h C hC (hCW.trans hWV)
  exact ⟨J ⊓ W, h1.inf hW hWV, fun x hx => ⟨h2 hx, hCW hx⟩⟩
theorem Big.two {V J J' : Subgroup G} (h : Big V) (h1 : IsCompactOpenIn V J) (h2 : IsCompactOpenIn V J') :
    ∃ J'', IsCompactOpenIn V J'' ∧ J ≤ J'' ∧ J' ≤ J'' := by
  obtain ⟨K, a, b⟩ := h (J ∪ J') (h1.2.1.union h2.2.1) (union_subset h1.1 h2.1)
  exact ⟨K, a, fun x hx => b (Or.inl hx), fun x hx => b (Or.inr hx)⟩
theorem IsCompactOpenIn.meas {V J : Subgroup G} (h : IsCompactOpenIn V J) : MeasurableSet (J : Set G) := h.2.1.measurableSet
def cj (q : G) (J : Subgroup G) : Subgroup G := J.comap (MulAut.conj q⁻¹).toMonoidHom
theorem mem_conjSubgroup_iff_inv_mul_mul {q x : G} {J : Subgroup G} : x ∈ cj q J ↔ q⁻¹ * x * q ∈ J := by
  simp [cj]
def cjH (q : G) : G ≃ₜ G := (Homeomorph.mulLeft q⁻¹).trans (Homeomorph.mulRight q)
theorem coe_conjSubgroup_eq_preimage (q : G) (J : Subgroup G) : (cj q J : Set G) = (fun x => q⁻¹ * x * q) ⁻¹' J :=
  Set.ext fun _ => mem_conjSubgroup_iff_inv_mul_mul
theorem measurableEmbedding_conj_inv (q : G) : MeasurableEmbedding fun x : G => q⁻¹ * x * q :=
  (cjH q).toMeasurableEquiv.measurableEmbedding
theorem IsCompactOpenIn.cj {V J : Subgroup G} (h : IsCompactOpenIn V J) {q : G} (hq : ∀ x, x ∈ V ↔ q⁻¹ * x * q ∈ V) :
    IsCompactOpenIn V (cj q J) := by
  obtain ⟨h1, h2, U, hU, h3⟩ := h
  refine ⟨fun x hx => (hq x).2 (h1 (mem_conjSubgroup_iff_inv_mul_mul.1 hx)), ?_, (fun x => q⁻¹ * x * q) ⁻¹' U, ?_,
    fun x hx hx' => mem_conjSubgroup_iff_inv_mul_mul.2 (h3 _ hx ((hq x).1 hx'))⟩
  · rw [coe_conjSubgroup_eq_preimage]; exact (cjH q).isClosedEmbedding.isCompact_preimage h2
  · exact (cjH q).continuous.continuousAt.preimage_mem_nhds (by simpa [cjH] using hU)

theorem IsCompactOpenIn.isOpen {V J : Subgroup G} (h : IsCompactOpenIn V J) : IsOpen (J.subgroupOf V : Set V) := by
  obtain ⟨-, -, U, hU, h3⟩ := h
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (show U ∈ nhds (1 : V).1 from hU)]
    with x hx using h3 _ hx x.2

theorem isSubgroupHaarMeasure_map_val {V : Subgroup G} (hV : IsClosed (V : Set G)) (hB : Big V) (μ : Measure V)
    [μ.IsHaarMeasure] : IsSubgroupHaarMeasure V (μ.map Subtype.val) := by
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  have he := hV.isClosedEmbedding_subtypeVal
  have hm : Measurable (Subtype.val : V → G) := measurable_subtype_coe
  have : μ.IsMulRightInvariant := right_of_union μ fun g => by
    obtain ⟨J, h1, h2⟩ := hB {g.1} isCompact_singleton (by simp)
    exact ⟨J.subgroupOf V, he.isCompact_preimage h1.2.1, h1.isOpen, h2 rfl⟩
  refine ⟨⟨fun K hK => ?_⟩, fun v hv => ?_, fun v hv => ?_, fun J hJ => ?_, fun q hq => ?_⟩
  · rw [Measure.map_apply hm hK.measurableSet]
    exact (he.isCompact_preimage hK).measure_lt_top
  · rw [Measure.map_map (by fun_prop) hm]
    conv_rhs => rw [← map_mul_left_eq_self μ ⟨v, hv⟩]
    rw [Measure.map_map hm (by fun_prop)]; rfl
  · rw [Measure.map_map (by fun_prop) hm]
    conv_rhs => rw [← map_mul_right_eq_self μ ⟨v, hv⟩]
    rw [Measure.map_map hm (by fun_prop)]; rfl
  · rw [Measure.map_apply hm hJ.meas]
    exact hJ.isOpen.measure_ne_zero μ ⟨1, (J.subgroupOf V).one_mem⟩
  · let e : V ≃* V :=
      { toFun := fun x => ⟨q⁻¹ * x.1 * q, (hq _).1 x.2⟩
        invFun := fun x => ⟨q * x.1 * q⁻¹, (hq _).2 (by simp [mul_assoc])⟩
        left_inv := fun x => Subtype.ext (by simp [mul_assoc])
        right_inv := fun x => Subtype.ext (by simp [mul_assoc])
        map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
    have c1 : Continuous e := Continuous.subtype_mk (by fun_prop) _
    have c2 : Continuous e.symm := Continuous.subtype_mk (by fun_prop) _
    have := e.isHaarMeasure_map μ c1 c2
    refine ⟨(μ.map e).haarScalarFactor μ, ?_⟩
    rw [← Measure.map_smul (hf := hm.aemeasurable), ← Measure.isMulLeftInvariant_eq_smul (μ.map e) μ,
      Measure.map_map (by fun_prop) hm, Measure.map_map hm c1.measurable]; rfl

theorem exists_subgroupHaarMeasure_map_conj_eq_smul {V : Subgroup G} (hV : IsClosed (V : Set G)) (hB : Big V) {t : G} {c : NNReal}
    (h : IsMod V t c) : ∃ ν, IsSubgroupHaarMeasure V ν ∧ ν.map (fun x => t⁻¹ * x * t) = c • ν := by
  obtain ⟨μ, hμ, h⟩ := h
  refine ⟨_, isSubgroupHaarMeasure_map_val hV hB μ, ?_⟩
  have hm : Measurable (Subtype.val : V → G) := measurable_subtype_coe
  ext s hs
  rw [Measure.map_map (by fun_prop) hm, Measure.map_apply (by fun_prop) hs, Measure.smul_apply,
    Measure.map_apply hm hs]
  exact h s hs
theorem conj_pow {ν : Measure G} {t : G} {c : NNReal} (h : ν.map (fun x => t⁻¹ * x * t) = c • ν) (j : ℕ) :
    ν.map (fun x => (t ^ j)⁻¹ * x * t ^ j) = c ^ j • ν := by
  induction j with
  | zero => simp
  | succ j ih =>
    have : (fun x => (t ^ (j + 1))⁻¹ * x * t ^ (j + 1)) =
        (fun x => t⁻¹ * x * t) ∘ fun x => (t ^ j)⁻¹ * x * t ^ j := by
      ext x; simp [pow_succ, mul_assoc]
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), ih, Measure.map_smul (hf := by fun_prop), h, smul_smul, pow_succ]
theorem int_conj {ν : Measure G} {t : G} {c : NNReal} (h : ν.map (fun x => t⁻¹ * x * t) = c • ν)
    (J : Subgroup G) (f : G → ℂ) :
    ∫ x in (cj t J : Set G), f (t⁻¹ * x * t) ∂ν = ((c : ℝ) : ℂ) * ∫ x in (J : Set G), f x ∂ν := by
  rw [coe_conjSubgroup_eq_preimage, ← (measurableEmbedding_conj_inv t).setIntegral_map, h, Measure.restrict_smul, integral_smul_nnreal_measure]
  simp [NNReal.smul_def]
theorem real_conj {ν : Measure G} {t : G} {c : NNReal} (h : ν.map (fun x => t⁻¹ * x * t) = c • ν)
    (J : Subgroup G) : ν.real (cj t J) = c * ν.real J := by
  have := int_conj h J fun _ => 1
  simp only [integral_const, mul_one, measureReal_restrict_apply_univ, Complex.real_smul] at this
  exact_mod_cast this
theorem IsSubgroupHaarMeasure.real_pos {V J : Subgroup G} {ν : Measure G} (h : IsSubgroupHaarMeasure V ν) (hJ : IsCompactOpenIn V J) : 0 < ν.real J := by
  have := h.fin
  exact ENNReal.toReal_pos (h.pos J hJ) hJ.2.1.measure_lt_top.ne
theorem IsSubgroupHaarMeasure.int_right {V J : Subgroup G} {ν : Measure G} (h : IsSubgroupHaarMeasure V ν) (hJ : J ≤ V) {v : G} (hv : v ∈ J)
    (f : G → ℂ) : ∫ x in (J : Set G), f (x * v) ∂ν = ∫ x in (J : Set G), f x ∂ν := by
  conv_rhs => rw [← h.right v (hJ hv), (show MeasurableEmbedding fun x : G => x * v from
    (MeasurableEquiv.mulRight v).measurableEmbedding).setIntegral_map]
  congr 2
  ext x; exact (J.mul_mem_cancel_right hv).symm
theorem IsSubgroupHaarMeasure.int_left {V : Subgroup G} {ν : Measure G} (h : IsSubgroupHaarMeasure V ν) {v : G} (hv : v ∈ V) (s : Set G)
    (f : G → ℂ) : ∫ x in (v * ·) ⁻¹' s, f (v * x) ∂ν = ∫ x in s, f x ∂ν := by
  conv_rhs => rw [← h.left v hv, (show MeasurableEmbedding fun x : G => v * x from
    (MeasurableEquiv.mulLeft v).measurableEmbedding).setIntegral_map]
end SymplecticTransfer.GeometricLemmaDoubleCoset
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
namespace SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem quad {M : Type} (φ : G → M) (hφ : IsLocallyConstant φ) (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν] (J : Set G) (hJ : IsCompact J) :
    ∃ (s : Finset M) (r : M → G) (c : M → ℂ), (∀ m ∈ s, r m ∈ J) ∧
      ∀ ℓ : M → ℂ, ∫ x in J, ℓ (φ x) ∂ν = ∑ m ∈ s, c m * ℓ (φ (r m)) := by
  classical
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  have hf : (φ '' J).Finite := by
    rw [image_eq_range]
    exact (hφ.comp_continuous continuous_subtype_val).range_finite
  have hr : ∀ m, ∃ r, m ∈ φ '' J → r ∈ J ∧ φ r = m := fun m => by
    by_cases h : m ∈ φ '' J
    · obtain ⟨r, h1, h2⟩ := h; exact ⟨r, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose r hr using hr
  have : IsFiniteMeasure (ν.restrict J) := isFiniteMeasure_restrict.2 hJ.measure_lt_top.ne
  have hm : ∀ m, MeasurableSet (φ ⁻¹' {m}) := fun m => (hφ _).measurableSet
  refine ⟨hf.toFinset, r, fun m => ((ν.restrict J).real (φ ⁻¹' {m}) : ℝ),
    fun m hm => (hr m (by simpa using hm)).1, fun ℓ => ?_⟩
  rw [setIntegral_congr_fun hJ.measurableSet (g := fun x => ∑ m ∈ hf.toFinset,
    (φ ⁻¹' {m}).indicator (fun _ => ℓ m) x), integral_finsetSum]
  · refine Finset.sum_congr rfl fun m h => ?_
    rw [integral_indicator_const _ (hm m), (hr m (by simpa using h)).2]
    simp
  · exact fun m _ => (integrable_const _).indicator (hm m)
  · intro x hx
    simp only
    rw [Finset.sum_eq_single (φ x)]
    · simp
    · intro m _ h; exact indicator_of_notMem (fun h' => h (Eq.symm h')) _
    · intro h; exact absurd (hf.mem_toFinset.2 ⟨x, hx, rfl⟩) h

def Supp {Y : Type} [Zero Y] (V W J : Subgroup G) (h : G → Y) : Prop :=
  ∀ x ∈ V, h x ≠ 0 → ∃ r ∈ W, ∃ j ∈ J, x = r * j
theorem Supp.mono {Y : Type} [Zero Y] {V W J J' : Subgroup G} {h : G → Y} (s : Supp V W J h)
    (hJ : J ≤ J') : Supp V W J' h := fun x hx h0 =>
  let ⟨r, hr, j, hj, e⟩ := s x hx h0; ⟨r, hr, j, hJ hj, e⟩
theorem Supp.of {Y Y' : Type} [Zero Y] [Zero Y'] {V W J : Subgroup G} {h : G → Y} {h' : G → Y'}
    (s : Supp V W J h) (e : ∀ x, h x = 0 → h' x = 0) : Supp V W J h' := fun x hx h0 =>
  s x hx fun h1 => h0 (e x h1)

variable {V W : Subgroup G} {ν ν₁ : Measure G}
theorem star (hν : IsSubgroupHaarMeasure V ν) (hν₁ : IsSubgroupHaarMeasure W ν₁) (hW : IsClosed (W : Set G)) (hWV : W ≤ V)
    {J J' : Subgroup G} (hJ : IsCompactOpenIn V J) (hJ' : IsCompactOpenIn V J') (hle : J ≤ J') {h : G → ℂ} (hc : Continuous h)
    (hs : Supp V W J h) : (ν₁.real (J ⊓ W : Subgroup G) : ℂ) * ∫ x in (J' : Set G), h x ∂ν =
      ∫ r in ((J' ⊓ W : Subgroup G) : Set G), ∫ x in (J : Set G), h (r * x) ∂ν ∂ν₁ := by
  have := hν.fin
  have := hν₁.fin
  have h1' := hJ'.inf hW hWV
  have h1 := hJ.inf hW hWV
  let T : Set (G × G) := {p | p.1⁻¹ * p.2 ∈ J}
  have hT : MeasurableSet T := hJ.meas.preimage (by fun_prop)
  let k : G → G → ℂ := fun r x => T.indicator (fun p => h p.2) (r, x)
  have hk : Integrable (Function.uncurry k)
      ((ν₁.restrict (J' ⊓ W : Subgroup G)).prod (ν.restrict J')) := by
    rw [Measure.prod_restrict]
    exact IntegrableOn.indicator
      ((hc.comp continuous_snd).continuousOn.integrableOn_compact (h1'.2.1.prod hJ'.2.1)) hT
  have A : ∀ r ∈ ((J' ⊓ W : Subgroup G) : Set G),
      ∫ x in (J : Set G), h (r * x) ∂ν = ∫ x in (J' : Set G), k r x ∂ν := by
    intro r hr
    have e : (fun x => k r x) = {x | r⁻¹ * x ∈ J}.indicator h := by
      ext x; rfl
    have m : MeasurableSet {x | r⁻¹ * x ∈ J} := hJ.meas.preimage (by fun_prop)
    rw [e, setIntegral_indicator m, ← hν.int_left (hWV hr.2) _ h]
    congr 2
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, SetLike.mem_coe, inv_mul_cancel_left]
    exact ⟨fun hx => ⟨J'.mul_mem hr.1 (hle hx), hx⟩, fun hx => hx.2⟩
  rw [setIntegral_congr_fun h1'.meas A, integral_integral_swap hk, ← integral_const_mul]
  refine setIntegral_congr_fun hJ'.meas fun x hx => ?_
  by_cases h0 : h x = 0
  · simp [k, indicator, h0]
  obtain ⟨r0, hr0, j, hj, rfl⟩ := hs x (hJ'.1 hx) h0
  have e : (fun r => k r (r0 * j)) = {r | r⁻¹ * (r0 * j) ∈ J}.indicator fun _ => h (r0 * j) := by
    ext x; rfl
  have m : MeasurableSet {r | r⁻¹ * (r0 * j) ∈ J} := hJ.meas.preimage (by fun_prop)
  rw [e, setIntegral_indicator m, ← hν₁.int_left hr0]
  have : (r0 * ·) ⁻¹' (((J' ⊓ W : Subgroup G) : Set G) ∩ {r | r⁻¹ * (r0 * j) ∈ J}) =
      (J ⊓ W : Subgroup G) := by
    have hr' : r0 ∈ J' := (J'.mul_mem_cancel_right (hle hj)).1 hx
    ext y
    have e1 : (r0 * y)⁻¹ * (r0 * j) = y⁻¹ * j := by group
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_inf, e1,
      J.mul_mem_cancel_right hj, inv_mem_iff, W.mul_mem_cancel_left hr0, J'.mul_mem_cancel_left hr']
    exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨hle a.1, a.2⟩, a.1⟩⟩
  rw [this]; simp

noncomputable def LL (W : Subgroup G) (ν ν₁ : Measure G) (J : Subgroup G) (h : G → ℂ) : ℂ :=
  (∫ x in (J : Set G), h x ∂ν) / (ν₁.real (J ⊓ W : Subgroup G) : ℝ)
theorem quotientIntegral_eq_of_le (hν : IsSubgroupHaarMeasure V ν) (hν₁ : IsSubgroupHaarMeasure W ν₁) (hW : IsClosed (W : Set G)) (hWV : W ≤ V)
    {J J' : Subgroup G} (hJ : IsCompactOpenIn V J) (hJ' : IsCompactOpenIn V J') (hle : J ≤ J') {h : G → ℂ} (hc : Continuous h)
    (hs : Supp V W J h) (hi : ∀ r ∈ W, ∀ x, h (r * x) = h x) : LL W ν ν₁ J' h = LL W ν ν₁ J h := by
  have e := star hν hν₁ hW hWV hJ hJ' hle hc hs
  rw [setIntegral_congr_fun (hJ'.inf hW hWV).meas (g := fun _ => ∫ x in (J : Set G), h x ∂ν)
    (fun r hr => by simp only [hi r hr.2])] at e
  have p1 := (hν₁.real_pos (hJ.inf hW hWV)).ne'
  have p2 := (hν₁.real_pos (hJ'.inf hW hWV)).ne'
  unfold LL
  rw [div_eq_div_iff (by exact_mod_cast p2) (by exact_mod_cast p1), mul_comm, e]
  simp [mul_comm]
theorem quotientIntegral_eq_of_support (hB : Big V) (hν : IsSubgroupHaarMeasure V ν) (hν₁ : IsSubgroupHaarMeasure W ν₁) (hW : IsClosed (W : Set G)) (hWV : W ≤ V)
    {J J' : Subgroup G} (hJ : IsCompactOpenIn V J) (hJ' : IsCompactOpenIn V J') {h : G → ℂ} (hc : Continuous h)
    (hs : Supp V W J h) (hs' : Supp V W J' h) (hi : ∀ r ∈ W, ∀ x, h (r * x) = h x) :
    LL W ν ν₁ J' h = LL W ν ν₁ J h := by
  obtain ⟨K, a, b, c⟩ := hB.two hJ hJ'
  rw [← quotientIntegral_eq_of_le hν hν₁ hW hWV hJ a b hc hs hi, quotientIntegral_eq_of_le hν hν₁ hW hWV hJ' a c hc hs' hi]
theorem LL_comp_conj_mul_eq (hB : Big V) (hν : IsSubgroupHaarMeasure V ν) (hν₁ : IsSubgroupHaarMeasure W ν₁) (hW : IsClosed (W : Set G)) (hWV : W ≤ V)
    {s v : G} {c c₁ : NNReal} (sV : ∀ x, x ∈ V ↔ s⁻¹ * x * s ∈ V) (sW : ∀ x, x ∈ W ↔ s⁻¹ * x * s ∈ W)
    (hv : v ∈ V) (m : ν.map (fun x => s⁻¹ * x * s) = c • ν) (m₁ : ν₁.map (fun x => s⁻¹ * x * s) = c₁ • ν₁)
    {J : Subgroup G} (hJ : IsCompactOpenIn V J) {h : G → ℂ} (hc : Continuous h)
    (hs : Supp V W J h) (hs' : Supp V W J fun x => h (s⁻¹ * x * s * v))
    (hi : ∀ r ∈ W, ∀ x, h (r * x) = h x) :
    LL W ν ν₁ J (fun x => h (s⁻¹ * x * s * v)) = ((c : ℝ) : ℂ) / ((c₁ : ℝ) : ℂ) * LL W ν ν₁ J h := by
  have sV' : ∀ x, x ∈ V ↔ s⁻¹⁻¹ * x * s⁻¹ ∈ V := fun x => by rw [sV (s⁻¹⁻¹ * x * s⁻¹)]; simp [mul_assoc]
  obtain ⟨K1, a1, b1, c1⟩ := hB.two hJ (hJ.cj sV')
  obtain ⟨K, a, b⟩ := hB (K1 ∪ {v}) (a1.2.1.union isCompact_singleton)
    (union_subset a1.1 (by simpa using hv))
  have hK : K1 ≤ K := fun x hx => b (Or.inl hx)
  have l1 : J ≤ cj s K := fun x hx => mem_conjSubgroup_iff_inv_mul_mul.2 (hK (c1 (mem_conjSubgroup_iff_inv_mul_mul.2 (by simpa [mul_assoc] using hx))))
  rw [← quotientIntegral_eq_of_le hν hν₁ hW hWV hJ (a.cj sV) l1 (by fun_prop) hs' (fun r hr x => by
      rw [← hi _ ((sW r).1 hr) (s⁻¹ * x * s * v)]; congr 1; group),
    ← quotientIntegral_eq_of_le hν hν₁ hW hWV hJ a (b1.trans hK) hc hs hi]
  unfold LL
  have e : cj s K ⊓ W = cj s (K ⊓ W) := by
    ext x; simp only [Subgroup.mem_inf, mem_conjSubgroup_iff_inv_mul_mul, ← sW x]
  rw [e, real_conj m₁, int_conj m K fun x => h (x * v), hν.int_right a.1 (b (Or.inr rfl))]
  push_cast
  rw [div_mul_div_comm]
end SymplecticTransfer.GeometricLemmaDoubleCoset
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
namespace SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y]

structure Act (P : Subgroup G) (ρ : G → Module.End ℂ Y) : Prop where
  mul : ∀ a ∈ P, ∀ b ∈ P, ∀ y, ρ (a * b) y = ρ a (ρ b y)
  sm : ∀ y, ∀ᶠ r in nhds (1 : G), r ∈ P → ρ r y = y
theorem Act.cont {P : Subgroup G} {ρ : G → Module.End ℂ Y} (h : Act P ρ) (ℓ : Y → ℂ) (y : Y) :
    ContinuousOn (fun r => ℓ (ρ r y)) P := by
  intro r0 hr0
  have c : Tendsto (fun r => r0⁻¹ * r) (nhds r0) (nhds 1) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (by simp)
  refine (continuousWithinAt_const (b := ℓ (ρ r0 y))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (c.eventually (h.sm y)), self_mem_nhdsWithin] with r h1 h2
  have m : r0⁻¹ * r ∈ P := P.mul_mem (P.inv_mem hr0) h2
  rw [← h1 m, ← h.mul _ hr0 _ m, h1 m]; simp
theorem lc_cont {φ : G → Y} (h : IsLocallyConstant φ) (ℓ : Y → ℂ) : Continuous fun x => ℓ (φ x) :=
  (h.comp ℓ).continuous

variable {P V W : Subgroup G} {ν ν₁ : Measure G} {ρ : G → Module.End ℂ Y}
theorem kill (hB : Big V) (hν₁ : IsSubgroupHaarMeasure W ν₁) (hW : IsClosed (W : Set G)) (hWV : W ≤ V) (hWP : W ≤ P)
    (hρ : Act P ρ) {y : Y} (hy : y ∈ Submodule.span ℂ {x | ∃ r ∈ W, ∃ y', x = ρ r y' - y'}) :
    ∃ J0, IsCompactOpenIn V J0 ∧ ∀ J, IsCompactOpenIn V J → J0 ≤ J → ∀ ℓ : Module.Dual ℂ Y,
      ∫ r in ((J ⊓ W : Subgroup G) : Set G), ℓ (ρ r y) ∂ν₁ = 0 := by
  have := hν₁.fin
  have I : ∀ J, IsCompactOpenIn V J → ∀ (ℓ : Module.Dual ℂ Y) y,
      IntegrableOn (fun r => ℓ (ρ r y)) ((J ⊓ W : Subgroup G) : Set G) ν₁ := fun J hJ ℓ y =>
    ((hρ.cont ℓ y).mono fun x hx => hWP hx.2).integrableOn_compact (hJ.inf hW hWV).2.1
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, hr, y', rfl⟩ := hx
    obtain ⟨J0, h1, h2⟩ := hB {r} isCompact_singleton (by simpa using hWV hr)
    refine ⟨J0, h1, fun J hJ hle ℓ => ?_⟩
    simp only [map_sub]
    rw [integral_sub (I J hJ ℓ _) (I J hJ ℓ _), sub_eq_zero,
      ← hν₁.int_right (J := J ⊓ W) inf_le_right ⟨hle (h2 rfl), hr⟩ fun r => ℓ (ρ r y')]
    exact setIntegral_congr_fun (hJ.inf hW hWV).meas fun x hx => by
      simp only [hρ.mul x (hWP hx.2) r (hWP hr)]
  | zero =>
    obtain ⟨J0, h1, -⟩ := hB ∅ isCompact_empty (empty_subset _)
    exact ⟨J0, h1, fun J _ _ ℓ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨J1, a1, b1⟩ := hx
    obtain ⟨J2, a2, b2⟩ := hy
    obtain ⟨J0, a, b, c⟩ := hB.two a1 a2
    refine ⟨J0, a, fun J hJ hle ℓ => ?_⟩
    simp only [map_add]
    rw [integral_add (I J hJ ℓ _) (I J hJ ℓ _), b1 J hJ (b.trans hle), b2 J hJ (c.trans hle), add_zero]
  | smul c x _ hx =>
    obtain ⟨J1, a1, b1⟩ := hx
    refine ⟨J1, a1, fun J hJ hle ℓ => ?_⟩
    simp only [map_smul, smul_eq_mul]
    rw [integral_const_mul, b1 J hJ hle, mul_zero]

def Van (ν : Measure G) (J : Subgroup G) (φ : G → Y) : Prop :=
  ∀ ℓ : Module.Dual ℂ Y, ∫ x in (J : Set G), ℓ (φ x) ∂ν = 0
theorem van_star (hν : IsSubgroupHaarMeasure V ν) (hν₁ : IsSubgroupHaarMeasure W ν₁) (hW : IsClosed (W : Set G)) (hWV : W ≤ V)
    {φ : G → Y} (hφ : IsLocallyConstant φ) (he : ∀ r ∈ W, ∀ x, φ (r * x) = ρ r (φ x))
    {J J' : Subgroup G} (hJ : IsCompactOpenIn V J) (hJ' : IsCompactOpenIn V J') (hle : J ≤ J') (hs : Supp V W J φ) {y : Y}
    (hy : ∀ ℓ : Module.Dual ℂ Y, ∫ x in (J : Set G), ℓ (φ x) ∂ν = ℓ y)
    (h0 : ∀ ℓ : Module.Dual ℂ Y, ∫ r in ((J' ⊓ W : Subgroup G) : Set G), ℓ (ρ r y) ∂ν₁ = 0) :
    Van ν J' φ := by
  intro ℓ
  have e := star hν hν₁ hW hWV hJ hJ' hle (lc_cont hφ ℓ) (hs.of fun x hx => by simp [hx])
  rw [setIntegral_congr_fun (hJ'.inf hW hWV).meas (g := fun r => ℓ (ρ r y)) (fun r hr => by
    simp only [he r hr.2]; exact hy (ℓ ∘ₗ ρ r)), h0, mul_eq_zero] at e
  exact e.resolve_left (by exact_mod_cast (hν₁.real_pos (hJ.inf hW hWV)).ne')
theorem van_mono (hν : IsSubgroupHaarMeasure V ν) (hν₁ : IsSubgroupHaarMeasure W ν₁) (hW : IsClosed (W : Set G)) (hWV : W ≤ V)
    {φ : G → Y} (hφ : IsLocallyConstant φ) (he : ∀ r ∈ W, ∀ x, φ (r * x) = ρ r (φ x))
    {J J' : Subgroup G} (hJ : IsCompactOpenIn V J) (hJ' : IsCompactOpenIn V J') (hle : J ≤ J') (hs : Supp V W J φ)
    (h : Van ν J φ) : Van ν J' φ :=
  van_star hν hν₁ hW hWV hφ he hJ hJ' hle hs (y := 0) (fun ℓ => by simpa using h ℓ) fun ℓ => by simp
theorem van_of_inv (hB : Big V) (hν : IsSubgroupHaarMeasure V ν) (hν₁ : IsSubgroupHaarMeasure W ν₁) (hW : IsClosed (W : Set G)) (hWV : W ≤ V)
    (hWP : W ≤ P) (hρ : Act P ρ)
    {φ : G → Y} (hφ : IsLocallyConstant φ) (he : ∀ r ∈ W, ∀ x, φ (r * x) = ρ r (φ x))
    {J : Subgroup G} (hJ : IsCompactOpenIn V J) (hs : Supp V W J φ)
    (h : ∀ ℓ : Module.Dual ℂ Y, (∀ r ∈ W, ∀ y, ℓ (ρ r y) = ℓ y) → ∫ x in (J : Set G), ℓ (φ x) ∂ν = 0) :
    ∃ J0, IsCompactOpenIn V J0 ∧ ∀ J', IsCompactOpenIn V J' → J0 ≤ J' → Van ν J' φ := by
  have := hν.fin
  obtain ⟨s, r, c, -, hq⟩ := quad φ hφ ν J hJ.2.1
  have hy : ∀ ℓ : Module.Dual ℂ Y, ∫ x in (J : Set G), ℓ (φ x) ∂ν = ℓ (∑ m ∈ s, c m • φ (r m)) :=
    fun ℓ => by rw [hq]; simp
  obtain ⟨J1, a1, b1⟩ := kill hB hν₁ hW hWV hWP hρ (y := ∑ m ∈ s, c m • φ (r m)) (by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := Submodule.span ℂ _),
      Submodule.mem_dualCoannihilator]
    intro ℓ hℓ
    rw [← hy]
    refine h ℓ fun r hr y => ?_
    have := (Submodule.mem_dualAnnihilator ℓ).1 hℓ (ρ r y - y) (Submodule.subset_span ⟨r, hr, y, rfl⟩)
    rwa [map_sub, sub_eq_zero] at this)
  obtain ⟨J0, a, b, c⟩ := hB.two hJ a1
  exact ⟨J0, a, fun J' hJ' hle =>
    van_star hν hν₁ hW hWV hφ he hJ hJ' (b.trans hle) hs hy (b1 J' hJ' (c.trans hle))⟩

theorem norm_iff {Q : Subgroup G} (hn : ∀ q ∈ Q, ∀ x ∈ V, q * x * q⁻¹ ∈ V) {q : G} (hq : q ∈ Q) (x : G) :
    x ∈ V ↔ q⁻¹ * x * q ∈ V :=
  ⟨fun h => by simpa using hn q⁻¹ (Q.inv_mem hq) x h, fun h => by simpa [mul_assoc] using hn q hq _ h⟩
theorem cen_pow {Q : Subgroup G} (hn : ∀ q ∈ Q, ∀ x ∈ V, q * x * q⁻¹ ∈ V) {t : G} (ht : t ∈ Q)
    (hc : ∀ q ∈ Q, q⁻¹ * t⁻¹ * q * t ∈ V) {q : G} (hq : q ∈ Q) (j : ℕ) :
    (t ^ j)⁻¹ * q * t ^ j * q⁻¹ ∈ V := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := V.mul_mem ((norm_iff hn ht _).1 ih) (hn q hq _ (hc q hq))
    convert this using 1
    rw [pow_succ]; group

theorem point {Q : Subgroup G} (hB : Big V) (hν : IsSubgroupHaarMeasure V ν) (hν₁ : IsSubgroupHaarMeasure (V ⊓ P) ν₁)
    (hW : IsClosed ((V ⊓ P : Subgroup G) : Set G)) (hρ : Act P ρ)
    (hn : ∀ q ∈ Q, ∀ x ∈ V, q * x * q⁻¹ ∈ V) {t : G} (ht : t ∈ Q) (htP : t ∈ P)
    (hc : ∀ q ∈ Q, q⁻¹ * t⁻¹ * q * t ∈ V) {cV cw : NNReal}
    (m : ν.map (fun x => t⁻¹ * x * t) = cV • ν) (m₁ : ν₁.map (fun x => t⁻¹ * x * t) = cw • ν₁)
    {N : ℕ} (a : Fin N → Module.End ℂ Y) (ha : ∀ j, ∀ p ∈ P, ∀ y, a j (ρ p y) = ρ p (a j y))
    (hann : ∀ ℓ : Module.Dual ℂ Y, (∀ r ∈ V ⊓ P, ∀ y, ℓ (ρ r y) = ℓ y) →
      ∀ y, ℓ (∑ j : Fin N, a j (ρ (t ^ (j : ℕ)) y)) = 0)
    {f : G → Y} (hf : IsLocallyConstant f) (he : ∀ p ∈ P, ∀ x, f (p * x) = ρ p (f x)) {q : G} (hq : q ∈ Q)
    {J : Subgroup G} (hJ : IsCompactOpenIn V J) (s0 : Supp V (V ⊓ P) J fun x => f (x * q))
    (s1 : ∀ j : Fin N, Supp V (V ⊓ P) J fun x => f (x * q * t ^ (j : ℕ)))
    (ℓ : Module.Dual ℂ Y) (hℓ : ∀ r ∈ V ⊓ P, ∀ y, ℓ (ρ r y) = ℓ y) :
    ∫ x in (J : Set G), ℓ (∑ j : Fin N, ((((cV / cw : NNReal) : ℝ) : ℂ) ^ (j : ℕ))⁻¹ •
      a j (f (x * q * t ^ (j : ℕ)))) ∂ν = 0 := by
  have := hν.fin
  have sV := fun j : ℕ => norm_iff hn (Q.pow_mem ht j)
  have sW : ∀ (j : ℕ) x, x ∈ V ⊓ P ↔ (t ^ j)⁻¹ * x * t ^ j ∈ V ⊓ P := fun j x => by
    simp only [Subgroup.mem_inf, ← sV j x, P.mul_mem_cancel_right (P.pow_mem htP j),
      P.mul_mem_cancel_left (P.inv_mem (P.pow_mem htP j))]
  have h1 := hJ.inf hW inf_le_left
  have c0 : ((cV : ℝ) : ℂ) ≠ 0 := by
    have := hν.real_pos (hJ.cj (norm_iff hn ht))
    rw [real_conj m] at this
    exact_mod_cast left_ne_zero_of_mul this.ne'
  have c1 : ((cw : ℝ) : ℂ) ≠ 0 := by
    have := hν₁.real_pos (h1.cj (by simpa using sW 1))
    rw [real_conj m₁] at this
    exact_mod_cast left_ne_zero_of_mul this.ne'
  let h : Fin N → G → ℂ := fun j x => ℓ (a j (ρ (t ^ (j : ℕ)) (f (x * q))))
  have hc' : ∀ j, Continuous (h j) := fun j =>
    lc_cont (hf.comp_continuous (continuous_mul_const q)) fun y => ℓ (a j (ρ (t ^ (j : ℕ)) y))
  have E : ∀ (j : Fin N) x, ℓ (a j (f (x * q * t ^ (j : ℕ)))) =
      h j ((t ^ (j : ℕ))⁻¹ * x * t ^ (j : ℕ) * ((t ^ (j : ℕ))⁻¹ * q * t ^ (j : ℕ) * q⁻¹)) := fun j x => by
    simp only [h]
    rw [← he _ (P.pow_mem htP _)]; congr 3; group
  have S : ∀ j : Fin N, ((((cV / cw : NNReal) : ℝ) : ℂ) ^ (j : ℕ))⁻¹ *
      ∫ x in (J : Set G), ℓ (a j (f (x * q * t ^ (j : ℕ)))) ∂ν = ∫ x in (J : Set G), h j x ∂ν := by
    intro j
    have e := LL_comp_conj_mul_eq hB hν hν₁ hW inf_le_left (sV j) (sW j) (cen_pow hn ht hc hq j) (conj_pow m j)
      (conj_pow m₁ j) hJ (hc' j) (s0.of fun x hx => by simp [h, hx])
      ((s1 j).of fun x hx => by rw [← E, hx]; simp) (fun r hr x => by
        have hr' : t ^ (j : ℕ) * r * (t ^ (j : ℕ))⁻¹ ∈ V ⊓ P := (sW j _).2 (by simpa [mul_assoc] using hr)
        simp only [h]
        rw [mul_assoc, he r hr.2, ← hρ.mul _ (P.pow_mem htP _) r hr.2,
          show t ^ (j : ℕ) * r = t ^ (j : ℕ) * r * (t ^ (j : ℕ))⁻¹ * t ^ (j : ℕ) by group,
          hρ.mul _ hr'.2 _ (P.pow_mem htP _), ha j _ hr'.2, hℓ _ hr'])
    have p : ((ν₁.real (J ⊓ (V ⊓ P) : Subgroup G) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (hν₁.real_pos h1).ne'
    simp only [LL, ← E] at e
    rw [← mul_div_assoc, div_left_inj' p] at e
    rw [e]; push_cast; rw [← div_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (div_ne_zero c0 c1))]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, S]
    rw [← integral_finsetSum _ fun j _ => (hc' j).continuousOn.integrableOn_compact hJ.2.1]
    have : ∀ x, ∑ j, h j x = 0 := fun x => by simpa [h] using hann ℓ hℓ (f (x * q))
    simp [this]
  · intro j _
    have : Continuous fun x => ℓ (a j (f (x * q * t ^ (j : ℕ)))) :=
      lc_cont (hf.comp_continuous (f := fun x => x * q * t ^ (j : ℕ)) (by fun_prop)) fun y => ℓ (a j y)
    exact Integrable.const_mul (this.continuousOn.integrableOn_compact hJ.2.1) _
end SymplecticTransfer.GeometricLemmaDoubleCoset
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
namespace SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y]

theorem isLocallyConstant_rt_of_fSmooth {F : G → Y} (hF : FSmooth F) : IsLocallyConstant fun x : G => rt x F := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y : G => x⁻¹ * y := by fun_prop
  have : ∀ᶠ y in nhds x, x⁻¹ * y ∈ stab F :=
    hc.continuousAt.preimage_mem_nhds (IsOpen.mem_nhds hF (by simp))
  filter_upwards [this] with y hy
  conv_rhs => rw [← mem_stab.1 hy, rightTranslate_rightTranslate]
  simp
theorem avg {F : G → Y} (hF : FSmooth F) (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (J : Set G)
    (hJ : IsCompact J) : ∃ (s : Finset (G → Y)) (r : (G → Y) → G) (c : (G → Y) → ℂ),
      (∀ m ∈ s, r m ∈ J) ∧ ∑ m ∈ s, c m = (ν.real J : ℝ) ∧ ∀ (ℓ : Module.Dual ℂ Y) g,
        ∫ x in J, ℓ (F (g * x)) ∂ν = ℓ ((∑ m ∈ s, c m • rt (r m) F) g) := by
  obtain ⟨s, r, c, h1, h2⟩ := quad _ (isLocallyConstant_rt_of_fSmooth hF) ν J hJ
  refine ⟨s, r, c, h1, by simpa using (h2 fun _ => 1).symm, fun ℓ g => ?_⟩
  simpa using h2 fun m => ℓ (m g)
theorem smoothFunction_finset_sum {ι : Type} (s : Finset ι) (f : ι → G → Y) (h : ∀ i ∈ s, FSmooth (f i)) :
    FSmooth (∑ i ∈ s, f i) :=
  Finset.sum_induction f FSmooth (fun _ _ => FSmooth.add) FSmooth.zero h
theorem van_near {F : G → Y} (hF : FSmooth F) (ν : Measure G) [IsFiniteMeasureOnCompacts ν]
    {J : Subgroup G} (hJ : IsCompact (J : Set G)) {q : G} (h : Van ν J fun x => F (q * x)) :
    ∀ᶠ q' in nhds q, Van ν J fun x => F (q' * x) := by
  obtain ⟨s, r, c, -, -, e⟩ := avg hF ν J hJ
  have := (smoothFunction_finset_sum s (fun m => c m • rt (r m) F)
    fun m _ => (hF.rt (r m)).comp (c m • ·)).isLocallyConstant.eventually_eq q
  filter_upwards [this] with q' hq' ℓ
  rw [e, hq', ← e, h ℓ]

variable {P Q V : Subgroup G} {ν ν₁ : Measure G} {ρ : G → Module.End ℂ Y}
theorem van_conj (hν : IsSubgroupHaarMeasure V ν) {q : G} (hq : ∀ x, x ∈ V ↔ q⁻¹ * x * q ∈ V) {J : Subgroup G}
    (hJ : IsCompactOpenIn V J) (F : G → Y) :
    (Van ν (cj q J) fun x => F (x * q)) ↔ Van ν J fun x => F (q * x) := by
  obtain ⟨c, m⟩ := hν.conj q hq
  have c0 : ((c : ℝ) : ℂ) ≠ 0 := by
    have := hν.real_pos (hJ.cj hq)
    rw [real_conj m] at this
    exact_mod_cast left_ne_zero_of_mul this.ne'
  refine forall_congr' fun ℓ => ?_
  have e := int_conj m J fun x => ℓ (F (q * x))
  simp only [← mul_assoc, mul_inv_cancel, one_mul] at e
  rw [e, mul_eq_zero, or_iff_right c0]

def HasCompactSupportModulo (P Q : Subgroup G) (f : G → Y) : Prop :=
  ∃ D, IsCompact D ∧ D ⊆ Q ∧ ∀ q ∈ Q, f q ≠ 0 → ∃ p ∈ P, ∃ d ∈ D, q = p * d
theorem HasCompactSupportModulo.supp {f : G → Y} (h : HasCompactSupportModulo P Q f) (hP : IsClosed (P : Set G)) (hQ : IsClosed (Q : Set G))
    (hV : IsClosed (V : Set G)) (hVQ : V ≤ Q)
    (hHV : IsClosed (((Q ⊓ P : Subgroup G) : Set G) * (V : Set G))) {D' : Set G} (h1 : IsCompact D')
    (h2 : D' ⊆ Q) : ∃ C, IsCompact C ∧ C ⊆ V ∧ ∀ q ∈ D', ∀ J : Subgroup G, C ⊆ (J : Set G) →
      Supp V (V ⊓ P) J fun x => f (x * q) := by
  obtain ⟨D, a, b, c⟩ := h
  obtain ⟨C, a', b', c'⟩ := supp_V P Q V hP hQ hV hVQ hHV D D' a h1 b h2
  refine ⟨C, a', b', fun q hq J hJ x hx h0 => ?_⟩
  obtain ⟨p, hp, d, hd, e⟩ := c _ (Q.mul_mem (hVQ hx) (h2 hq)) h0
  obtain ⟨r, hr, y, hy, e'⟩ := c' x hx q hq p hp d hd e
  exact ⟨r, hr, y, hJ hy, e'⟩

theorem unif (hB : Big V) (hν : IsSubgroupHaarMeasure V ν) (hν₁ : IsSubgroupHaarMeasure (V ⊓ P) ν₁) (hP : IsClosed (P : Set G))
    (hQ : IsClosed (Q : Set G)) (hV : IsClosed (V : Set G)) (hVQ : V ≤ Q)
    (hHV : IsClosed (((Q ⊓ P : Subgroup G) : Set G) * (V : Set G)))
    (hn : ∀ q ∈ Q, ∀ x ∈ V, q * x * q⁻¹ ∈ V)
    {F : G → Y} (hF : FSmooth F) (he : ∀ p ∈ P, ∀ x, F (p * x) = ρ p (F x)) (hs : HasCompactSupportModulo P Q F)
    (pt : ∀ q ∈ Q, ∃ J0, IsCompactOpenIn V J0 ∧ ∀ J, IsCompactOpenIn V J → J0 ≤ J → Van ν J fun x => F (x * q)) :
    ∃ J, IsCompactOpenIn V J ∧ ∀ q ∈ Q, Van ν J fun x => F (q * x) := by
  have := hν.fin
  have hW : IsClosed ((V ⊓ P : Subgroup G) : Set G) := hV.inter hP
  obtain ⟨D, a, b, c⟩ := id hs
  obtain ⟨C, a', b', c'⟩ := hs.supp hP hQ hV hVQ hHV a b
  let C1 := (fun p : G × G => p.1⁻¹ * p.2 * p.1) '' (D ×ˢ C)
  have hC1 : IsCompact C1 := (a.prod a').image (by fun_prop)
  have hC1V : C1 ⊆ V := by
    rintro _ ⟨⟨q, x⟩, ⟨hq, hx⟩, rfl⟩
    exact (norm_iff hn (b hq) x).1 (b' hx)
  obtain ⟨J1, j1, k1⟩ := hB C1 hC1 hC1V
  have mono : ∀ q ∈ D, ∀ J J', IsCompactOpenIn V J → IsCompactOpenIn V J' → J1 ≤ J → J ≤ J' → (Van ν J fun x => F (q * x)) →
      Van ν J' fun x => F (q * x) := by
    intro q hq J J' hJ hJ' l1 l2 h
    have n := norm_iff hn (b hq)
    rw [← van_conj hν n hJ] at h
    rw [← van_conj hν n hJ']
    exact van_mono (ρ := ρ) (φ := fun x => F (x * q)) hν hν₁ hW inf_le_left
      (hF.isLocallyConstant.comp_continuous (continuous_mul_const q))
      (fun r hr x => by rw [mul_assoc r, he r hr.2]) (hJ.cj n) (hJ'.cj n)
      (fun x hx => mem_conjSubgroup_iff_inv_mul_mul.2 (l2 (mem_conjSubgroup_iff_inv_mul_mul.1 hx)))
      (c' q hq _ fun x hx => mem_conjSubgroup_iff_inv_mul_mul.2 (l1 (k1 ⟨(q, x), ⟨hq, hx⟩, rfl⟩))) h
  obtain ⟨J, hJ, H⟩ : ∃ J0, IsCompactOpenIn V J0 ∧ ∀ J, IsCompactOpenIn V J → J0 ≤ J → ∀ q ∈ D, Van ν J fun x => F (q * x) := by
    refine a.induction_on (p := fun s => ∃ J0, IsCompactOpenIn V J0 ∧ ∀ J, IsCompactOpenIn V J → J0 ≤ J → ∀ q ∈ s,
      Van ν J fun x => F (q * x)) ⟨J1, j1, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨J0, h1, h2⟩
      exact ⟨J0, h1, fun J hJ l q hq => h2 J hJ l q (hst hq)⟩
    · rintro s t ⟨J2, h1, h2⟩ ⟨J3, h3, h4⟩
      obtain ⟨J0, x, y, z⟩ := hB.two h1 h3
      exact ⟨J0, x, fun J hJ l q hq => hq.elim (h2 J hJ (y.trans l) q) (h4 J hJ (z.trans l) q)⟩
    · intro q hq
      obtain ⟨J2, h1, h2⟩ := pt q (b hq)
      have n := norm_iff hn (b hq)
      obtain ⟨J0, x, y, z⟩ := hB.two j1 (h1.cj (norm_iff hn (Q.inv_mem (b hq))))
      have v0 : Van ν J0 fun x => F (q * x) := (van_conj hν n x F).1 (h2 _ (x.cj n) fun u hu =>
        mem_conjSubgroup_iff_inv_mul_mul.2 (z (mem_conjSubgroup_iff_inv_mul_mul.2 (by simpa [mul_assoc] using hu))))
      exact ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds (van_near hF ν x.2.1 v0)) self_mem_nhdsWithin,
        J0, x, fun J hJ l q' hq' => mono q' hq'.2 J0 J x hJ y l hq'.1⟩
  refine ⟨J, hJ, fun q hq ℓ => ?_⟩
  by_cases h0 : ∀ x ∈ J, F (q * x) = 0
  · rw [setIntegral_congr_fun hJ.meas (g := fun _ => 0) fun x hx => by simp [h0 x hx]]; simp
  push Not at h0
  obtain ⟨x0, hx0, h0⟩ := h0
  obtain ⟨p, hp, d, hd, e⟩ := c _ (Q.mul_mem hq (hVQ (hJ.1 hx0))) h0
  have e1 := hν.int_left (hJ.1 hx0) J fun x => ℓ (F (q * x))
  have e2 : (x0 * ·) ⁻¹' (J : Set G) = J := Set.ext fun x => J.mul_mem_cancel_left hx0
  rw [← e1, e2, ← H J hJ le_rfl d hd (ℓ ∘ₗ ρ p)]
  simp only [← mul_assoc, e, LinearMap.comp_apply, ← he p hp]
end SymplecticTransfer.GeometricLemmaDoubleCoset
end
