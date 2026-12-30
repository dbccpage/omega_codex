import Gln.ForMathlib.Group.Malcev
import Gln.ForMathlib.Topology.ProperCovering

open Filter Function Matrix Set Topology
open scoped MatrixGroups Pointwise Real

namespace Matrix.SpecialLinearGroup

def translation : AddChar ℝ SL(2, ℝ) where
  toFun t := ⟨!![1, t; 0, 1], by simp⟩
  map_zero_eq_one' := Subtype.ext one_fin_two.symm
  map_add_eq_mul' s t := Subtype.ext (show _ = !![1, s; 0, 1] * !![1, t; 0, 1] by simp [add_comm])

@[simp] theorem coe_translation (t : ℝ) : (translation t).1 = !![1, t; 0, 1] := rfl

@[fun_prop] theorem continuous_translation : Continuous translation :=
  continuous_induced_rng.2 (show Continuous fun t : ℝ ↦ !![1, t; 0, 1] by fun_prop)

theorem continuous_entry (i j : Fin 2) : Continuous fun γ : SL(2, ℝ) ↦ γ i j :=
  continuous_subtype_val.matrix_elem i j

noncomputable def cuspPosition (γ : SL(2, ℝ)) : ℝ := -γ 0 0 / γ 1 0

theorem inv_mul_mul_apply {γ δ : SL(2, ℝ)} (hγ : γ 1 0 ≠ 0) (hδ : δ 1 0 ≠ 0) (t : ℝ) :
    (γ⁻¹ * (translation t)⁻¹ * δ) 1 0 = γ 1 0 * δ 1 0 *
    (t - (γ.cuspPosition - δ.cuspPosition)) := by
  simp [cuspPosition, adjugate_fin_two, vecMul, dotProduct, field]
  ring

theorem conj_translation (t : ℝ) (γ : SL(2, ℝ)) :
    (translation t * γ * (translation t)⁻¹) 1 0 = γ 1 0 ∧
    (γ 1 0 ≠ 0 → cuspPosition (translation t * γ * (translation t)⁻¹) = γ.cuspPosition - t) := by
  simp +contextual [cuspPosition, adjugate_fin_two, Matrix.mul_apply, vecMul, dotProduct, field]
  grind

theorem conj_translation_apply (g : SL(2, ℝ)) :
    (g⁻¹ * translation 1 * g) 0 1 = g 1 1 ^ 2 ∧ (g⁻¹ * translation 1 * g) 1 0 = -g 1 0 ^ 2 := by
  simp [Matrix.mul_apply, adjugate_fin_two]
  grind

end Matrix.SpecialLinearGroup

open Matrix.SpecialLinearGroup

namespace Subgroup

structure HasWidthOneCusp (Γ : Subgroup SL(2, ℝ)) : Prop where
  translation_mem : translation 1 ∈ Γ
  eq_translation {γ} : γ ∈ Γ → γ 1 0 = 0 → ∃ n : ℤ, γ = translation n ∨ γ = -translation n
  one_le {γ} : γ ∈ Γ → γ 1 0 ≠ 0 → 1 ≤ |γ 1 0|

theorem shimizu_lemma {Γ : Subgroup SL(2, ℝ)} (shift_mem : translation 1 ∈ Γ)
    {ε : ℝ} (pos : 0 < ε) (le : ∀ γ ∈ Γ, γ 1 0 ≠ 0 → ε ≤ |γ 1 0|) {γ} (mem : γ ∈ Γ)
    (ne : γ 1 0 ≠ 0) : 1 ≤ |γ 1 0| := by
  have squares (n : ℕ) : ε ≤ |γ 1 0| ^ 2 ^ n := by
    induction n generalizing γ with
    | zero => simpa using le γ mem ne
    | succ n ih =>
      simpa [-coe_mul, conj_translation_apply, ne, ← pow_mul, pow_succ' 2, ← sq_abs (γ 1 0),
        -sq_abs] using
        ih (mul_mem (mul_mem (inv_mem mem) shift_mem) mem)
  by_contra! lt
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one pos lt
  exact small.not_ge
    ((squares n).trans (pow_le_pow_of_le_one (abs_nonneg _) lt.le n.lt_two_pow_self.le))

theorem uniformly_discrete_of_hasWidthOneCusp (γ₀ : SL(2, ℝ)) : ∃ O ∈ 𝓝 γ₀,
    ∀ {Γ : Subgroup SL(2, ℝ)} {γ δ}, Γ.HasWidthOneCusp → γ ∈ Γ → δ ∈ Γ → γ ∈ O → δ ∈ O → γ = δ := by
  have near : ∀ᶠ q in 𝓝 (γ₀, γ₀), ∀ i j, dist ((q.1⁻¹ * q.2) i j) ((1 : SL(2, ℝ)) i j) < 1 := by
    simp only [eventually_all]
    exact fun i j ↦ (((continuous_entry i j).comp (by fun_prop)).dist
      continuous_const).continuousAt.eventually_lt_const (by simp)
  obtain ⟨O, hO, near_on⟩ := mem_prod_self_iff.1 (nhds_prod_eq.ge near)
  refine ⟨O, hO, fun {Γ γ δ} cusped γ_mem δ_mem hγ hδ ↦ ?_⟩
  have close : ∀ i j, dist ((γ⁻¹ * δ) i j) ((1 : SL(2, ℝ)) i j) < 1 :=
    @near_on (γ, δ) ⟨hγ, hδ⟩
  have mem : γ⁻¹ * δ ∈ Γ := mul_mem (inv_mem γ_mem) δ_mem
  have c_eq : (γ⁻¹ * δ) 1 0 = 0 := by
    have lt : |(γ⁻¹ * δ) 1 0| < 1 := by simpa [-coe_mul] using close 1 0
    by_contra ne
    exact lt.not_ge (cusped.one_le mem ne)
  obtain ⟨n, (eq : γ⁻¹ * δ = translation n) | (eq : γ⁻¹ * δ = -translation n)⟩ :=
    cusped.eq_translation mem c_eq
  · have lt : |(n : ℝ)| < 1 := by simpa [eq] using close 0 1
    obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (mod_cast lt)
    simpa [inv_mul_eq_one] using eq
  ·
    exact absurd (close 0 0) (by norm_num [eq, Real.dist_eq])

open UpperHalfPlane in
theorem HasWidthOneCusp.finite {Γ : Subgroup SL(2, ℝ)} (h : Γ.HasWidthOneCusp) (R : ℝ) :
    {γ ∈ Γ | γ • I ∈ Metric.closedBall I R}.Finite := by
  have discrete : IsDiscrete (Γ : Set SL(2, ℝ)) := by
    refine .of_nhdsWithin fun γ hγ ↦ le_pure_iff.2 ?_
    obtain ⟨O, hO, unique⟩ := uniformly_discrete_of_hasWidthOneCusp γ
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with δ hδ near
      using unique h hδ hγ near (mem_of_mem_nhds hO)
  have := discrete.to_subtype
  have compact : IsCompact {γ : SL(2, ℝ) | γ • I ∈ Metric.closedBall I R} :=
    isProperMap_smul_I.isCompact_preimage (isCompact_closedBall I R)
  exact (compact.inter_left isClosed_of_discreteTopology).finite (discrete.mono inter_subset_left)

theorem HasWidthOneCusp.countable {Γ : Subgroup SL(2, ℝ)} (h : Γ.HasWidthOneCusp) :
    (Γ : Set SL(2, ℝ)).Countable :=
  (countable_iUnion fun n : ℕ ↦ (h.finite n).countable).mono fun _ hγ ↦ by
    simpa [show _ ∈ Γ from hγ] using exists_nat_ge _

section Limit

variable {κ : Type*} {Γ Δ : κ → Subgroup SL(2, ℝ)} {Λ : Subgroup SL(2, ℝ)} {l : Filter κ} {R : ℝ}

variable (Γ l) in
def clusterPoints : Set SL(2, ℝ) := {γ | ∃ᶠ q in l ×ˢ 𝓝 γ, q.2 ∈ Γ q.1}

theorem exists_ultrafilter_of_mem_clusterPoints {γ} (hγ : γ ∈ clusterPoints Γ l) :
    ∃ 𝒰 : Ultrafilter κ, ↑𝒰 ≤ l ∧ γ ∈ clusterPoints Γ 𝒰 :=
  have ⟨𝒰, le⟩ := @Ultrafilter.exists_le _ _ (frequently_iff_neBot.1 hγ)
  have ⟨le, mem⟩ := le_inf_iff.1 le
  ⟨𝒰.map Prod.fst, tendsto_fst.mono_left le, (tendsto_map.prodMk
    (tendsto_snd.mono_left le)).frequently (Eventually.frequently (le_principal_iff.1 mem))⟩

open UpperHalfPlane in
theorem exists_mem_clusterPoints_smul_eq {z w : ℍ}
    (close : ∀ N ∈ 𝓝 (w, z), ∃ᶠ i in l, ∃ δ ∈ Γ i, ∃ v, (δ • v, v) ∈ N) :
    ∃ γ ∈ clusterPoints Γ l, γ • z = w := by
  let f (q : SL(2, ℝ) × ℍ) := (q.1 • q.2, q.2)
  let pairs := l.bind fun i ↦ 𝓟 {q : SL(2, ℝ) × ℍ | q.1 ∈ Γ i}
  have images : MapClusterPt (w, z) pairs f := mapClusterPt_iff_frequently.2 fun N hN ↦ by
    simpa [pairs, f] using close N hN
  obtain ⟨⟨γ, _⟩, ⟨⟩, cluster⟩ :=
    (ProperSMul.isProperMap_smul_pair).clusterPt_of_mapClusterPt images
  refine ⟨γ, frequently_iff.2 fun hU ↦ ?_, rfl⟩
  obtain ⟨A, large, O, hO, subset⟩ := mem_prod_iff.1 hU
  have meets : ∃ᶠ i in l, ∃ δ ∈ Γ i, δ ∈ O := by
    simpa [pairs] using clusterPt_iff_frequently.1 cluster _ (continuousAt_fst hO)
  obtain ⟨i, ⟨δ, mem, near⟩, hi⟩ := (meets.and_eventually large).exists
  exact ⟨(i, δ), subset ⟨hi, near⟩, mem⟩

open UpperHalfPlane in
variable (Λ R) in
def IsGeneratedWithin : Prop := Λ ≤ closure {γ ∈ Λ | γ • I ∈ Metric.closedBall I R}

open UpperHalfPlane in
theorem eventually_le_of_isGeneratedWithin (cusped : ∀ i, (Γ i).HasWidthOneCusp)
    (generated : ∀ᶠ i in l, (Γ i).IsGeneratedWithin R)
    (persists : ∀ γ ∈ clusterPoints Γ l, γ • I ∈ Metric.closedBall I R →
      ∀ O ∈ 𝓝 γ, ∀ᶠ i in l, ∃ δ ∈ Γ i ⊓ Δ i, δ ∈ O) : ∀ᶠ i in l, Γ i ≤ Δ i := by
  have near (γ) (short : γ • I ∈ Metric.closedBall I R) :
      ∀ᶠ q in l ×ˢ 𝓝 γ, q.2 ∈ Γ q.1 → q.2 ∈ Δ q.1 := by
    by_cases cluster : γ ∈ clusterPoints Γ l
    · obtain ⟨O, hO, unique⟩ := uniformly_discrete_of_hasWidthOneCusp γ
      filter_upwards [(persists γ cluster short O hO).prod_mk hO]
        with ⟨i, δ⟩ ⟨⟨ε, ⟨in_Γ, in_Δ⟩, ε_O⟩, δ_O⟩ hδ
      rwa [unique (cusped i) hδ in_Γ δ_O ε_O]
    · exact (not_frequently.1 cluster).mono fun _ ↦ Not.elim
  have compact := isProperMap_smul_I.isCompact_preimage (isCompact_closedBall I R)
  filter_upwards [generated, Eventually.curry (compact.mem_prod_nhdsSet_of_forall near)]
    with i generated inside
  exact generated.trans ((closure_le _).2 fun γ hγ ↦ inside.self_of_nhdsSet γ hγ.2 hγ.1)

end Limit

variable {Y : Type} [TopologicalSpace Y] {Γ : Y → Subgroup SL(2, ℝ)} {y₀ : Y}

variable (Γ) in
structure IsContinuousFamily : Prop where
  hasWidthOneCusp (y) : (Γ y).HasWidthOneCusp
  clusterPoints_eq {y} {𝒰 : Ultrafilter Y} : ↑𝒰 ≤ 𝓝 y → clusterPoints Γ 𝒰 = Γ y
  exists_isGeneratedWithin (y) : ∃ R, ∀ᶠ y' in 𝓝 y, (Γ y').IsGeneratedWithin R

variable (Γ) in
abbrev familyProj (q : {q : Y × SL(2, ℝ) // q.2 ∈ Γ q.1}) : Y := q.val.1

variable (Γ) in
def sections : Subgroup C(Y, SL(2, ℝ)) := (pi univ Γ).comap ContinuousMap.coeFnMonoidHom

variable (Γ) in
def evalSection (y : Y) : sections Γ →* SL(2, ℝ) := .mk' (·.1 y) fun _ _ ↦ rfl

section Connected

variable [PreconnectedSpace Y] (cusped : ∀ y, (Γ y).HasWidthOneCusp) (y y' : Y)
include cusped

theorem lowerLeft_pos_of_pos (s : sections Γ) (pos : 0 < s.1 y 1 0) : 0 < s.1 y' 1 0 := by
  have one_le (a) : s.1 a 1 0 ≠ 0 → 1 ≤ |s.1 a 1 0| := (cusped a).one_le (s.2 a trivial)
  have ne_half (a) (_ : a ∈ univ) : s.1 a 1 0 ≠ 1 / 2 := fun half ↦
    absurd (one_le a) (by norm_num [half])
  exact one_half_pos.trans <| isPreconnected_univ.lt_of_ne
    ((continuous_entry 1 0).comp s.1.continuous).continuousOn ne_half ⟨y, trivial, by grind⟩ trivial

theorem floor_cuspPosition_sub {s t : sections Γ} (hs : ∀ y, 0 < s.1 y 1 0)
    (ht : ∀ y, 0 < t.1 y 1 0) : ⌊cuspPosition (s.1 y) - cuspPosition (t.1 y)⌋ =
      ⌊cuspPosition (s.1 y') - cuspPosition (t.1 y')⌋ := by
  refine eq_of_forall_gt_iff fun n ↦ ?_
  let τ : sections Γ := ⟨.const _ (translation 1), fun y _ ↦ (cusped y).translation_mem⟩
  have lt_iff (y) : ⌊cuspPosition (s.1 y) - cuspPosition (t.1 y)⌋ < n ↔
      0 < (s⁻¹ * (τ ^ n)⁻¹ * t).1 y 1 0 := by
    change _ ↔ 0 < ((s.1 y)⁻¹ * (translation 1 ^ n)⁻¹ * t.1 y) 1 0
    rw [← AddChar.map_zsmul_eq_zpow, inv_mul_mul_apply (hs y).ne' (ht y).ne',
      mul_pos_iff_of_pos_left (mul_pos (hs y) (ht y)), sub_pos, Int.floor_lt, zsmul_one]
  rw [lt_iff, lt_iff]
  exact ⟨lowerLeft_pos_of_pos cusped _ _ _, lowerLeft_pos_of_pos cusped _ _ _⟩

end Connected

namespace IsContinuousFamily

variable (limit : IsContinuousFamily Γ)
include limit

theorem fg : Group.FG (Γ y₀) :=
  have ⟨R, generated⟩ := limit.exists_isGeneratedWithin y₀
  (Group.fg_iff_subgroup_fg _).2 <| (fg_iff _).2 ⟨_, ((closure_le _).2 (sep_subset ..)).antisymm
    generated.self_of_nhds, (limit.hasWidthOneCusp y₀).finite R⟩

theorem isLocalHomeomorph : IsLocalHomeomorph (familyProj Γ) := by
  have injective : IsLocallyInjective (familyProj Γ) := isLocallyInjective_iff_nhds.2 fun q ↦ by
    obtain ⟨O, hO, unique⟩ := uniformly_discrete_of_hasWidthOneCusp q.val.2
    refine ⟨_, continuous_subtype_val.snd.continuousAt hO, ?_⟩
    rintro ⟨⟨y, γ⟩, hγ⟩ γ_O ⟨⟨_, δ⟩, hδ⟩ δ_O ⟨⟩
    obtain rfl : γ = δ := unique (limit.hasWidthOneCusp y) hγ hδ γ_O δ_O
    rfl
  refine injective.isLocalHomeomorph continuous_subtype_val.fst
    (.of_nhds_le fun ⟨⟨y, γ⟩, hγ⟩ N hN ↦ ?_)
  obtain ⟨V, hV : V ∈ 𝓝 (y, γ), subset : Subtype.val ⁻¹' V ⊆ familyProj Γ ⁻¹' N⟩ :=
    (mem_nhds_induced ..).1 (Filter.mem_map.1 hN :)
  have meets : ∀ᶠ x in 𝓝 y, ∃ δ ∈ Γ x, (x, δ) ∈ V := by
    refine mem_iff_ultrafilter.2 fun 𝒰 le ↦ Ultrafilter.frequently_iff_eventually.1 ?_
    have cluster : ∃ᶠ q in ↑𝒰 ×ˢ 𝓝 γ, q.2 ∈ Γ q.1 := (limit.clusterPoints_eq le).ge hγ
    have near : ∀ᶠ q in ↑𝒰 ×ˢ 𝓝 γ, q ∈ V := Filter.prod_mono_left _ le (nhds_prod_eq.ge hV)
    exact tendsto_fst.frequently ((cluster.and_eventually near).mono fun q h ↦ ⟨q.2, h⟩)
  exact meets.mono fun x ⟨δ, mem, hV⟩ ↦ subset (a := ⟨(x, δ), mem⟩) hV

theorem exists_local_section {γ} (hγ : γ ∈ Γ y₀) :
    ∃ s : Y → SL(2, ℝ), s y₀ = γ ∧ ∀ᶠ y in 𝓝 y₀, s y ∈ Γ y ∧ ContinuousAt s y := by
  have local_homeo := limit.isLocalHomeomorph
  let e := local_homeo.localInverseAt ⟨(y₀, γ), hγ⟩
  refine ⟨fun y ↦ (e y).val.2, congrArg (·.val.2) local_homeo.localInverseAt_apply_self, ?_⟩
  filter_upwards [e.open_source.mem_nhds local_homeo.apply_self_mem_localInverseAt_source] with y hy
  exact ⟨congr(Γ $(local_homeo.apply_localInverseAt_of_mem hy)).le (e y).2,
    (continuousAt_subtype_val.comp (e.continuousAt hy)).snd⟩

theorem exists_local_generators (y₀ : Y) : ∃ S : Set (Y → SL(2, ℝ)), ∀ᶠ y in 𝓝 y₀,
    Γ y ≤ closure ((· y) '' S) ∧ ∀ s ∈ S, s y ∈ Γ y ∧ ContinuousAt s y := by
  obtain ⟨R, generated⟩ := limit.exists_isGeneratedWithin y₀
  choose! s centre hs using fun γ ↦ limit.exists_local_section (y₀ := y₀) (γ := γ)
  let F := {γ ∈ Γ y₀ | γ • UpperHalfPlane.I ∈ Metric.closedBall .I R}
  have generate : ∀ᶠ y in 𝓝 y₀, Γ y ≤ closure ((s · y) '' F) := by
    refine eventually_le_of_isGeneratedWithin limit.hasWidthOneCusp generated
      fun γ cluster short O hO ↦ ?_
    obtain ⟨𝒰, finer, cluster⟩ := exists_ultrafilter_of_mem_clusterPoints cluster
    have hγ : γ ∈ Γ y₀ := (limit.clusterPoints_eq finer).le cluster
    have close : ∀ᶠ y in 𝓝 y₀, s γ y ∈ O := (hs γ hγ).self_of_nhds.2 (by rwa [centre γ hγ])
    filter_upwards [hs γ hγ, close] with y hy close
      using ⟨_, ⟨hy.1, subset_closure ⟨γ, ⟨hγ, short⟩, rfl⟩⟩, close⟩
  have defined : ∀ᶠ y in 𝓝 y₀, ∀ γ ∈ F, s γ y ∈ Γ y ∧ ContinuousAt (s γ) y :=
    ((limit.hasWidthOneCusp y₀).finite R).eventually_all.2 fun γ hγ ↦ hs γ hγ.1
  exact ⟨s '' F, by simpa only [image_image, forall_mem_image] using generate.and defined⟩

theorem isCoveringMap [LocallyConnectedSpace Y] : IsCoveringMap (familyProj Γ) := fun y₀ ↦ by
  obtain ⟨S, near⟩ := limit.exists_local_generators y₀
  obtain ⟨W, ⟨isOpen, mem, connected⟩, on_W⟩ :=
    (LocallyConnectedSpace.open_connected_basis y₀).eventually_iff.1 near
  choose generate s_mem s_continuous using on_W
  have value (x : W) (s) (hs : s ∈ S) : s x ∈ (evalSection (fun x : W ↦ Γ x) x).range :=
    have continuous : Continuous fun x : W ↦ s x := continuous_iff_continuousAt.2
      fun x ↦ (s_continuous x.2 s hs).comp continuousAt_subtype_val
    let σ : sections fun x : W ↦ Γ x := ⟨⟨_, continuous⟩, fun x _ ↦ s_mem x.2 s hs⟩
    ⟨σ, rfl⟩
  have := Subtype.preconnectedSpace connected.2
  have separated : IsSeparatedMap (familyProj Γ) := fun _ _ same ne ↦
    separated_by_continuous continuous_subtype_val.snd fun eq ↦ ne (Subtype.ext (Prod.ext same eq))
  refine .of_lifts limit.isLocalHomeomorph separated isOpen.isOpenEmbedding_subtypeVal ?_ ⟨y₀, mem⟩
  rintro ⟨⟨_, γ⟩, hγ⟩ x rfl
  obtain ⟨σ, rfl⟩ := (closure_le _).2 (forall_mem_image.2 (value x)) (generate x.2 hγ)
  let lift (x : W) : {q : Y × SL(2, ℝ) // q.2 ∈ Γ q.1} := ⟨(x, σ.1 x), σ.2 x trivial⟩
  exact ⟨⟨lift, by fun_prop⟩, rfl, rfl⟩

variable [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]

theorem evalSection_injective (y : Y) : Injective (evalSection Γ y) := by
  rintro ⟨s, hs⟩ ⟨t, ht⟩ (eq : s y = t y)
  have same := limit.isCoveringMap.eq_of_comp_eq
    (g₁ := fun x ↦ ⟨(x, s x), hs x trivial⟩) (g₂ := fun x ↦ ⟨(x, t x), ht x trivial⟩)
    (by fun_prop) (by fun_prop) rfl y (by simp [eq])
  exact Subtype.ext (ContinuousMap.ext fun x ↦ congr(($same x).val.2))

theorem range_evalSection (y : Y) : (evalSection Γ y).range = Γ y := by
  refine le_antisymm (fun _ ⟨s, eq⟩ ↦ eq ▸ s.2 y trivial) fun γ hγ ↦ ?_
  obtain ⟨F, ⟨start, lifts⟩, -⟩ :=
    limit.isCoveringMap.existsUnique_continuousMap_lifts (.id Y) y ⟨(y, γ), hγ⟩ rfl
  let s : C(Y, SL(2, ℝ)) := ⟨_, F.continuous.subtype_val.snd⟩
  exact ⟨⟨s, fun x _ ↦ congr(Γ ($lifts x)).le (F x).2⟩, congr(($start).val.2)⟩

theorem residuallyFinite_mulAut :
    Group.ResiduallyFinite (MulAut (sections Γ)) ∧ Countable (MulAut (sections Γ)) := by
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  have injective := limit.evalSection_injective y
  have : Group.FG (evalSection Γ y).range := limit.range_evalSection y ▸ limit.fg
  let e := MonoidHom.ofInjective injective
  have : Group.FG (sections Γ) :=
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have : Group.ResiduallyFinite (sections Γ) := Group.residuallyFinite_of_injective_matrix
    (coeMonoidHom.comp (evalSection Γ y)) (Subtype.val_injective.comp injective)
  exact ⟨MulAut.residuallyFinite _, MulAut.countable _⟩

end IsContinuousFamily

variable {H : Type} [Group H] [MulAction H Y] [ContinuousConstSMul H Y]
  (invariant : ∀ (h : H) y, Γ (h • y) = Γ y)

def monodromy : H →* MulAut (sections Γ) :=
  let : MulDistribMulAction H (sections Γ) :=
    { smul h s := ⟨s.1.comp ⟨(h⁻¹ • ·), by fun_prop⟩, fun y _ ↦ (invariant ..).le (s.2 _ trivial)⟩
      one_smul s := Subtype.ext (ContinuousMap.ext fun _ ↦ congrArg s.1 (by simp))
      mul_smul _ _ s := Subtype.ext (ContinuousMap.ext fun _ ↦ congrArg s.1 (by simp [mul_smul]))
      smul_one _ := rfl
      smul_mul _ _ _ := rfl }
  MulDistribMulAction.toMulAut ..

end Subgroup
