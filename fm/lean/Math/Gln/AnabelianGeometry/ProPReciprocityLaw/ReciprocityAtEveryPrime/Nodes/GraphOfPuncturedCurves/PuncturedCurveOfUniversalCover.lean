import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.ModelCover
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GraphOfPuncturedCurves.UniversalProPCoverDefinitions

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Graph
open Filter Topology MulAction AnabelianReciprocityLaw.Layers.Places Descent Descent.Models
open Forms.Rigidity (Place IsFunctionField isFunctionField_iff)
open scoped Pointwise

variable {p : ℕ} {k M F Ω D J : Type} [Field k] [Field M] [Field F] [Field Ω] [Algebra M Ω] [Algebra F Ω] [Group D]
  [MulSemiringAction D F]

theorem fg_fieldRange [Algebra k M] [Algebra k F] [Algebra.EssFiniteType k M] (f : M →ₐ[k] F) : f.fieldRange.FG :=
  let e : M ≃ₐ[k] f.fieldRange := .ofInjectiveField f
  IntermediateField.essFiniteType_iff.1 (.of_surjective e.toAlgHom e.surjective)

theorem apply_root (k : Type) [Field k] [IsAlgClosed k] [Algebra k M] [Algebra k Ω] [IsScalarTower k M Ω]
    [IsFunctionField k M] [IsAlgClosure M Ω] [NeZero p] {s : Gal(Ω/M)} {r : Ω} (h : s (r ^ p) = r ^ p) :
    (s ^ p) r = r ∧
      ∀ (V : Place k Ω) u, s • V.ring = V.ring → s u = u → V.ring.valuation r = V.ring.valuation u → s r = r := by
  have := IsAlgClosure.isAlgClosed (K := Ω) M
  obtain ⟨_, trdeg⟩ := (isFunctionField_iff k M).1 ‹_›
  let L := (IsScalarTower.toAlgHom k M Ω).fieldRange
  let e : M ≃ₐ[k] L := .ofInjectiveField _
  let C : AnabelianReciprocityLaw.FieldCurve k := ⟨Ω, L, fg_fieldRange _, e.trdeg_eq.symm.trans trdeg,
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _,
    .ringHom_of_comp_eq (e : M →+* L) (RingHom.id Ω) e.injective Function.surjective_id rfl, ∅, Set.finite_empty⟩
  let t : Gal(C.Ω/C.F) := .ofRingEquiv (f := s.toRingEquiv) (e.surjective.forall.2 s.commutes)
  have geometric : t ∈ C.geometric := (C.mem_geometric t).2 fun x hx => by
    obtain ⟨c, rfl⟩ := (isAlgebraic_iff (Algebra.ofId k Ω)).1 hx
    exact (s.restrictScalars k).commutes c
  refine ⟨?_, fun V u keeps => ?_⟩
  · have := pow_apply_root (n := p) geometric h
    rwa [AlgEquiv.coe_pow] at this ⊢
  · have hV : V.ring ∈ C.places := ⟨V.ne_top, fun _ => mem_of_isAlgebraic V.algebraMap_mem⟩
    exact inertia_apply_root (n := p) hV (mem_inertia hV geometric keeps) h

variable [TopologicalSpace D] [IsTopologicalGroup D]

namespace IsCover
variable [Algebra k Ω] {z : J → D} {π : Gal(Ω/M) →* D} {O : J → Place k Ω} (h : IsCover p F z π O)
include h

theorem smul_comap (s : Gal(Ω/M)) (V : ValuationSubring Ω) :
    π s • V.comap (algebraMap F Ω) = (s • V).comap (algebraMap F Ω) :=
  smul_eq_iff.2 fun y => by simp [h.map_smul, mem_smul_iff]

theorem stabilizer_le_ker {V : Place k Ω}
    (hV : ∀ j, (O j).ring.comap (algebraMap M Ω) ≠ V.ring.comap (algebraMap M Ω)) : stabilizer _ V.ring ≤ π.ker :=
  fun s hs => (h.eq_one_iff s).2 fun _ _ _ _ le => le V hV hs

variable [T2Space D] [IsGalois M Ω]

theorem stabilizer_comap (V : ValuationSubring Ω) : stabilizer D (V.comap (algebraMap F Ω)) = (stabilizer _ V).map π := by
  refine le_antisymm (h.surjective.forall.2 fun s hs => ?_) ?_
  · obtain ⟨t, ht, e⟩ := exists_mem_smul_eq (H := π.ker) (V := s • V) (W := V) (isClosed_singleton.preimage h.continuous)
      fun x hx => by
        obtain ⟨y, rfl⟩ := h.mem_range x hx
        exact SetLike.ext_iff.1 ((h.smul_comap s V).symm.trans hs) y
    exact ⟨t * s, (mul_smul ..).trans e, (map_mul ..).trans (mul_eq_right.2 ht)⟩
  · rintro _ ⟨s, hs : s • V = V, rfl⟩
    exact (h.smul_comap s V).trans (by rw [hs])

theorem conj_mem_iff (j : J) (γ x : D) : γ⁻¹ * x * γ ∈ procyclicSubgroup (z j) ↔
    x • γ • (O j).ring.comap (algebraMap F Ω) = γ • (O j).ring.comap (algebraMap F Ω) := by
  rw [← h.map_stabilizer, ← h.stabilizer_comap, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]

theorem exists_conj_mem {j : J} {V : ValuationSubring Ω} {x : D}
    (lies : (O j).ring.comap (algebraMap M Ω) = V.comap (algebraMap M Ω))
    (hx : x • V.comap (algebraMap F Ω) = V.comap (algebraMap F Ω)) : ∃ γ, γ⁻¹ * x * γ ∈ procyclicSubgroup (z j) := by
  obtain ⟨s, rfl⟩ := exists_smul_eq_of_comap_eq lies rfl
  exact ⟨π s, (h.conj_mem_iff ..).2 (by rwa [h.smul_comap])⟩

theorem faithfulSMul : FaithfulSMul D F := by
  refine faithfulSMul_iff.2 <| h.surjective.forall.2 fun s hs =>
    (InfiniteGalois.fixingSubgroup_fixedField ⟨π.ker, isClosed_singleton.preimage h.continuous⟩).le (x := s) ?_
  rintro ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := h.mem_range x hx
  exact (h.map_smul s y).symm.trans (congrArg _ (hs y))

omit [T2Space D] in
theorem forall_smul_eq_iff [Algebra M F] [IsScalarTower M F Ω] {y : F} :
    (∀ x : D, x • y = y) ↔ y ∈ Set.range (algebraMap M F) := by
  simp only [h.surjective.forall (p := (· • y = y))]
  simpa only [Set.mem_range, ← (algebraMap F Ω).injective.eq_iff, h.map_smul, ← IsScalarTower.algebraMap_apply] using
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (algebraMap F Ω y)).symm

variable [Algebra k F] [IsScalarTower k F Ω] [Algebra.IsAlgebraic F Ω]

theorem mem_cuspidal [Nonempty J] [SMulCommClass D k F] (x : D) :
    x ∈ cuspidal z ↔ ∃ V : ValuationSubring F, V ≠ ⊤ ∧ (∀ c, algebraMap k F c ∈ V) ∧ x • V = V := by
  refine ⟨fun ⟨j, γ, hx⟩ => ⟨_, fun top => ?_, fun c => ?_, (h.conj_mem_iff ..).1 hx⟩, fun ⟨W, ne, mem, hx⟩ => ?_⟩
  · exact comap_ne_top (F := F) (O j).ne_top (top_unique fun y _ => (smul_eq_iff.1 top y).2 trivial)
  · simpa [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← IsScalarTower.algebraMap_apply] using
      (O j).algebraMap_mem c
  obtain ⟨V, rfl⟩ := exists_comap_eq (algebraMap F Ω) W
  by_cases! lies : ∃ j, (O j).ring.comap (algebraMap M Ω) = V.comap (algebraMap M Ω)
  · exact lies.imp fun j lies => h.exists_conj_mem lies hx
  obtain ⟨s, hs, rfl⟩ := (h.stabilizer_comap V).le hx
  have : π s = 1 := h.stabilizer_le_ker (V := ⟨V, fun e => ne (top_unique fun _ _ => e.ge trivial),
    fun c => IsScalarTower.algebraMap_apply k F Ω c ▸ mem c⟩) lies hs
  exact ⟨Classical.ofNonempty, 1, by simp [this]⟩

omit [T2Space D] in
theorem exists_root [Fact p.Prime] [IsAlgClosed k] [Algebra k M] [IsScalarTower k M Ω] [IsFunctionField k M]
    [IsAlgClosure M Ω] {U : Subgroup D} [U.Normal] (hU : IsPGroup p (D ⧸ U)) {f : F} (fixed : U ≤ stabilizer D f)
    (hf : ∀ V : ValuationSubring F, V ≠ ⊤ → (∀ c, algebraMap k F c ∈ V) → ∃ u, V.valuation f = V.valuation u ^ p) :
    ∃ u, f = u ^ p := by
  have := IsAlgClosure.isAlgClosed (K := Ω) M
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω f) (NeZero.pos p)
  have root {s} (hs : π s ∈ U) := apply_root k (p := p) (s := s) (r := r) (by rw [hr, ← h.map_smul, fixed hs])
  let H := stabilizer Gal(Ω/M) r
  have hH : IsOpen (H : Set Gal(Ω/M)) := stabilizer_isOpen_of_isIntegral r
  have := H.quotient_finite_of_isOpen hH
  have := H.finiteIndex_of_finite_quotient
  have pGroup : IsPGroup p (Gal(Ω/M) ⧸ H.normalCore) := (isPGroup_quotient_iff _).2 fun s => by
    obtain ⟨n, hn⟩ := (isPGroup_quotient_iff _).1 hU (π s)
    refine ⟨n + 1, fun t => ?_⟩
    rw [pow_succ, pow_mul, ← conj_pow]
    exact (root (by simpa only [map_mul, map_pow, map_inv] using Subgroup.Normal.conj_mem ‹_› _ hn (π t))).1
  have unramified (V : Place k Ω) {s} (hs : π s = 1) (keeps : s • V.ring = V.ring) : s ∈ H := by
    obtain ⟨u, hu⟩ := hf (V.ring.comap (algebraMap F Ω)) (comap_ne_top V.ne_top) fun c => by
      simpa [← IsScalarTower.algebraMap_apply] using V.algebraMap_mem c
    have e : (V.ring.comap (algebraMap F Ω)).valuation.IsEquiv (V.ring.valuation.comap (algebraMap F Ω)) :=
      Valuation.isEquiv_iff_val_lt_one.2 (valuation_comap_lt_one_iff V.ring _ _)
    rw [← map_pow, e.eq_iff, Valuation.comap_apply, ← hr, map_pow, map_pow,
      pow_left_inj₀ zero_le zero_le (NeZero.ne p)] at hu
    exact (root (hs ▸ U.one_mem)).2 V (algebraMap F Ω u) keeps (by rw [← h.map_smul, hs, one_smul]) hu
  obtain ⟨u, rfl⟩ := h.mem_range r fun s => H.normalCore_le <| (h.eq_one_iff s).1 s.2 H.normalCore inferInstance
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen hH)))
    (IsPGroup.iff_card.1 pGroup) fun V hV s hs t => unramified
      ⟨t • V.ring, fun top => V.ne_top (top_unique fun y _ => (smul_eq_iff.1 top y).2 trivial), fun c =>
        (mem_smul_iff ..).2 (Set.mem_of_eq_of_mem ((t.symm.restrictScalars k).commutes c) (V.algebraMap_mem c))⟩
      (π.normal_ker.conj_mem s (h.stabilizer_le_ker hV hs) t) (by simpa [mul_smul] using hs)
  exact ⟨u, (algebraMap F Ω).injective (by rw [map_pow, hr])⟩

end IsCover

theorem exists_puncturedCurve_of_isCover (p : ℕ) [Fact p.Prime] : CoversAreCurves p := by
  intro M F Ω D E J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z π O incl proj lift h hz
    isClosedEmbedding continuous_proj isOpen ker_proj lift_incl lift_algebraMap eventually_lift_eq keeps
  have := Algebra.charZero_of_charZero (PadicAlgCl p) M
  have := IsScalarTower.to₁₃₄ (PadicAlgCl p) M F Ω
  have : Algebra.IsAlgebraic F Ω := .tower_top (K := M) F
  have : Algebra.IsAlgebraic M F := .tower_bot M F Ω
  have : Nonempty J := let ⟨_, _, _, _, _, _, e, pos, _⟩ := hz; ⟨e ⟨0, pos⟩⟩
  have := h.faithfulSMul
  have : SMulCommClass D (PadicAlgCl p) F := ⟨fun x c y => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul',
      h.forall_smul_eq_iff.2 ⟨_, (IsScalarTower.algebraMap_apply _ M F c).symm⟩]⟩
  obtain ⟨_, trdeg⟩ := (isFunctionField_iff (PadicAlgCl p) M).1 ‹_›
  obtain ⟨act, incl_act⟩ : ∃ act : E →* MulAut D, ∀ e x, incl (act e x) = e * incl x * e⁻¹ :=
    have : incl.range.Normal := ker_proj ▸ proj.normal_ker
    ⟨(MulAut.congr (MonoidHom.ofInjective isClosedEmbedding.injective).symm).toMonoidHom.comp MulAut.conjNormal,
      fun e x => MonoidHom.apply_ofInjective_symm isClosedEmbedding.injective _⟩
  have act_cusp (e j) : ∃ γ, γ⁻¹ * act e (z j) * γ ∈ procyclicSubgroup (z j) := by
    obtain ⟨V, hV⟩ := exists_comap_eq (algebraMap F Ω) (((O j).ring.comap (algebraMap F Ω)).comap (lift e⁻¹).toRingHom)
    have mem (y) : algebraMap F Ω y ∈ V ↔ algebraMap F Ω (lift e⁻¹ y) ∈ (O j).ring := SetLike.ext_iff.1 hV y
    refine h.exists_conj_mem (V := V) (SetLike.ext fun a => ?_) (smul_eq_iff.2 fun y => ?_)
    · rw [ValuationSubring.mem_comap, keeps e⁻¹, ← mem, ← IsScalarTower.algebraMap_apply]
      rfl
    have := smul_eq_iff.1 (((h.stabilizer_comap _).trans (h.map_stabilizer j)).ge
      (subset_closure (Subgroup.mem_zpowers (z j)))) (lift e⁻¹ y)
    simpa [mem, ← lift_incl, incl_act] using this
  have fixed : FixedPoints.intermediateField D = (IsScalarTower.toAlgHom (PadicAlgCl p) M F).fieldRange :=
    SetLike.ext fun _ => h.forall_smul_eq_iff
  have continuous : Continuous proj.rangeRestrict := continuous_proj.subtype_mk _
  refine ⟨{
    E, F, incl, proj, act, lift, isClosedEmbedding, continuous_proj, ker_proj, incl_act, act_cusp, lift_incl
    lift_algebraMap, eventually_lift_eq
    isOpenMap_proj := isOpen.isOpenMap_subtype_val.comp (MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (continuous.isClosedMap.isQuotientMap continuous proj.rangeRestrict_surjective)).isOpenMap
    trdeg := by rw [← trdeg_add_eq _ M, trdeg, trdeg_eq_zero, add_zero]
    fg := fixed ▸ fg_fieldRange _
    mem_cuspidal := h.mem_cuspidal
    exists_root f := ?_ }, .id E, continuous_id, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((stabilizer D f).isOpen_of_mem_nhds (g := 1) <| ((isClosedEmbedding.continuous.tendsto' 1 1 incl.map_one).eventually
      (eventually_lift_eq f)).mono fun x hx => (lift_incl x f).symm.trans hx) (one_mem _)
  exact h.exists_root (hz.1 U) hU

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Graph
