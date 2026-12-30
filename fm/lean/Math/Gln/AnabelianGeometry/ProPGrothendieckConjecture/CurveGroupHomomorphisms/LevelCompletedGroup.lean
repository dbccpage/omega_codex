import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.UnramifiedSurfaceGroups

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal

section
variable {p : ℕ} [Fact p.Prime] {Γ Γ' G Q : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] [CompactSpace Γ']
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

omit [CompactSpace Γ] in
theorem levelGroup_normalCore_index_primePow (ρ : Γ' →* Γ) (hc : Continuous ρ) (hi : Function.Injective ρ) (hn : ρ.range.Normal) {a b : ℕ}
    (ha : ρ.range.index = p ^ a) (N : Subgroup Γ') [N.Normal] (hN : IsOpen (N : Set Γ')) (hb : N.index = p ^ b) :
    IsOpen ((N.map ρ).normalCore : Set Γ) ∧ ∃ e, (N.map ρ).normalCore.index = p ^ e := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : (N.map ρ).FiniteIndex := ⟨by
    rw [Subgroup.index_map_of_injective N hi, ha, hb]
    exact mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hp)⟩
  have hcl : IsClosed (N.map ρ : Set Γ) := hc.isClosedMap _ (N.isClosed_of_isOpen hN)
  refine ⟨Subgroup.isOpen_of_isClosed_of_finiteIndex _ ((N.map ρ).normalCore_isClosed hcl), IsPGroup.iff_card.1 fun x => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨a + b, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  intro c
  obtain ⟨y, hy⟩ := hn.conj_mem _ (ρ.range.pow_index_mem x) c
  refine ⟨y ^ N.index, N.pow_index_mem y, ?_⟩
  rw [map_pow, hy, conj_pow, ← pow_mul, ha, hb, pow_add]

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [T2Space G] in
theorem proP_of_surjective_from_openSubgroup (hG : ProP p G) {V : Subgroup G} (hV : IsOpen (V : Set G)) (q : V →* Q) (hc : Continuous q)
    (hs : Function.Surjective q) : ProP p Q := by
  intro U hU _
  have h1 : IsOpen ((U.comap q).map V.subtype : Set G) := hV.isOpenMap_subtype_val _ (hU.preimage hc)
  have : Finite (G ⧸ (U.comap q).map V.subtype) := Subgroup.quotient_finite_of_isOpen _ h1
  have : ((U.comap q).map V.subtype).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, hn⟩ := hG _ (Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ h1))) inferInstance
  have h2 := Subgroup.index_dvd_of_le ((U.comap q).map V.subtype).normalCore_le
  rw [hn, Subgroup.index_map_subtype, Subgroup.index_comap_of_surjective U hs] at h2
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Fact.out).1 (Dvd.dvd.trans (Dvd.intro _ rfl) h2)
  exact ⟨i, hi⟩

omit [CompactSpace Γ] [T2Space Q] in
theorem level_quotient_eq_one_iff_forall_open_normal (hG : ProP p G) (π : Γ →* G) (hs : Function.Surjective π) (ρ : Γ' →* Γ) (hc : Continuous ρ) (hi : Function.Injective ρ)
    {V : Subgroup G} (hV : IsOpen (V : Set G)) [V.Normal] (hr : ρ.range = V.comap π)
    (J : Set Γ) (hJ : ∀ δ ∈ J, ∀ c, c * δ * c⁻¹ ∈ J)
    (h0 : ∀ N : Subgroup Γ, N.Normal → IsOpen (N : Set Γ) → (∃ e, N.index = p ^ e) → (∀ δ ∈ J, π δ = 1 → δ ∈ N) → π.ker ≤ N)
    (JV : Set V) (hJV : ∀ v, v ∈ JV ↔ ∃ δ ∈ J, π δ = v.1) (r : Γ' →* V) (hrc : Continuous r) (hre : ∀ γ, (r γ).1 = π (ρ γ))
    (hrs : Function.Surjective r) (q : V →* Q) (hqc : Continuous q) (hqs : Function.Surjective q)
    (hk : q.ker = (Subgroup.closure JV).topologicalClosure) (γ : Γ') :
    q (r γ) = 1 ↔ ∀ N : Subgroup Γ', N.Normal → IsOpen (N : Set Γ') → (∃ e, N.index = p ^ e) → (∀ δ, ρ δ ∈ J → δ ∈ N) → γ ∈ N := by
  constructor
  · rintro h N hN hNo ⟨b, hb⟩ hI
    obtain ⟨a, ha⟩ := hG V hV inferInstance
    rw [← Subgroup.index_comap_of_surjective V hs, ← hr] at ha
    obtain ⟨h1, h2⟩ := levelGroup_normalCore_index_primePow ρ hc hi (hr ▸ inferInstance) ha N hNo hb
    have h3 := h0 _ inferInstance h1 h2 fun δ hδ e c => by
      obtain ⟨y, hy⟩ : c * δ * c⁻¹ ∈ ρ.range := by
        rw [hr, Subgroup.mem_comap]
        simp [e]
      exact ⟨y, hI y (hy ▸ hJ δ hδ c), hy⟩
    have h4 : q.ker ≤ N.map r := by
      rw [hk]
      refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun v hv => ?_)
        (hrc.isClosedMap _ (N.isClosed_of_isOpen hNo))
      obtain ⟨δ, hδ, e⟩ := (hJV v).1 hv
      obtain ⟨y, rfl⟩ : δ ∈ ρ.range := by
        rw [hr, Subgroup.mem_comap, e]
        exact v.2
      exact ⟨y, hI y hδ, Subtype.ext ((hre y).trans e)⟩
    obtain ⟨n, hn, e⟩ := h4 h
    obtain ⟨y, hy, e'⟩ := (N.map ρ).normalCore_le (h3 (x := ρ (n⁻¹ * γ)) (by
      rw [MonoidHom.mem_ker, ← hre, map_mul, map_inv, e, inv_mul_cancel]; rfl))
    have := N.mul_mem hn hy
    rwa [hi e', mul_inv_cancel_left] at this
  · intro h
    by_contra hne
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := q (r γ))) (Ne.symm hne)
    obtain ⟨e, he⟩ := proP_of_surjective_from_openSubgroup hG hV q hqc hqs U.toSubgroup U.isOpen inferInstance
    refine hU (h (U.toSubgroup.comap (q.comp r)) inferInstance (U.isOpen.preimage (hqc.comp hrc))
      ⟨e, (Subgroup.index_comap_of_surjective (f := q.comp r) _ (hqs.comp hrs)).trans he⟩ fun δ hδ => ?_) rfl
    have : r δ ∈ q.ker := hk ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ((hJV _).2 ⟨_, hδ, (hre δ).symm⟩))
    show q (r δ) ∈ U.toSubgroup
    rw [show q (r δ) = 1 from this]
    exact one_mem _
end

section
variable {k M Ω : Type} [Field k] [Field M] [Algebra k M] [Field Ω] [Algebra k Ω] [Algebra M Ω] [IsScalarTower k M Ω]

theorem galois_toRingAut_linear_over_constants [Algebra.IsAlgebraic M Ω] : Lin k (MulSemiringAction.toRingAut (Ω ≃ₐ[M] Ω) Ω) :=
  ⟨fun f c => by rw [IsScalarTower.algebraMap_apply k M Ω]; exact f.commutes _, fun z => stabilizer_isOpen_of_isIntegral z⟩

theorem exists_ine_iff_exists_stable_place [IsGalois M Ω] (δ : Ω ≃ₐ[M] Ω) :
    (∃ (P : Place k M) (O : ValuationSubring Ω), CurveSurfaceGroup.Ine P O δ) ↔ ∃ O : Place k Ω, ∀ z, z ∈ O.1 ↔ δ z ∈ O.1 := by
  constructor
  · rintro ⟨P, O, h1, h2⟩
    refine ⟨⟨O, fun c => ?_, fun e => P.2.2 (top_unique fun z _ => ?_)⟩, h2⟩
    · rw [IsScalarTower.algebraMap_apply k M Ω]
      exact (h1 ▸ P.2.1 c : algebraMap k M c ∈ O.comap (algebraMap M Ω))
    · rw [← h1, e]; trivial
  · rintro ⟨O, h⟩
    obtain ⟨P, hP⟩ := (CompactGroupGalois.compact_group_place_orbits k M (Ω ≃ₐ[M] Ω) Ω _ (IsScalarTower.toAlgHom k M Ω) galois_toRingAut_linear_over_constants fun z =>
      (InfiniteGalois.mem_range_algebraMap_iff_fixed z).symm).2.1 O
    exact ⟨P, O.1, hP, h⟩

theorem exists_place_stabilized_conj {KK G : Type} [Field KK] [Algebra k KK] [Group G] {af : G →* RingAut KK}
    (h : ∀ f c, af f (algebraMap k KK c) = algebraMap k KK c) {d : G} (hd : ∃ O : Place k KK, MapsPlaceTo af d O O) (c : G) :
    ∃ O : Place k KK, MapsPlaceTo af (c * d * c⁻¹) O O := by
  obtain ⟨O, hO⟩ := hd
  obtain ⟨O', h'⟩ := quo_mv h c O
  exact ⟨O', quo_mul (quo_inv h') (quo_mul hO h')⟩

variable [CharZero k] [IsAlgClosed k] [IsGalois M Ω] {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
  {π : (Ω ≃ₐ[M] Ω) →* G} {T : BranchedGaloisCover k G} {e : T.KK →ₐ[k] Ω}

theorem exists_place_stabilizer_lift (hc : Continuous π) (hs : Function.Surjective π) (h : isFieldOfKernel π T e) (g : G) :
    (∃ P : Place k T.KK, MapsPlaceTo T.af g P P) ↔
      ∃ δ, (∃ O : Place k Ω, MapsPlaceTo (MulSemiringAction.toRingAut (Ω ≃ₐ[M] Ω) Ω) δ O O) ∧ π δ = g := by
  have hk : IsClosed (π.ker : Set (Ω ≃ₐ[M] Ω)) := isClosed_singleton.preimage hc
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 hk.isCompact
  have hl := galois_toRingAut_linear_over_constants (k := k) (M := M) (Ω := Ω)
  obtain ⟨h1, h2, h3⟩ := CompactGroupGalois.compact_group_place_orbits k T.KK π.ker Ω ((MulSemiringAction.toRingAut (Ω ≃ₐ[M] Ω) Ω).comp π.ker.subtype) e
    ⟨fun f c => hl.1 _ c, fun z => (hl.2 z).preimage continuous_subtype_val⟩
    fun z => ⟨fun h' => (h.1 z).2 fun v hv => h' ⟨v, hv⟩, fun h' f => (h.1 z).1 h' f.1 f.2⟩
  have dn : ∀ {s O O'} {P P' : Place k T.KK}, O.1.comap (e : T.KK →+* Ω) = P.1 → O'.1.comap (e : T.KK →+* Ω) = P'.1 →
      MapsPlaceTo (k := k) (MulSemiringAction.toRingAut (Ω ≃ₐ[M] Ω) Ω) s O O' → MapsPlaceTo T.af (π s) P P' := fun {s O O' _ _} a b hm z => by
    rw [← a, ← b]
    show e z ∈ O.1 ↔ e _ ∈ O'.1
    rw [h.2]
    exact hm _
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨s, rfl⟩ := hs g
    obtain ⟨O, hO⟩ := h1 P
    obtain ⟨O1, m1⟩ := quo_mv hl.1 s O
    obtain ⟨P1, hP1⟩ := h2 O1
    have h4 := quo_mul (quo_inv (dn hO hP1 m1)) hP
    obtain ⟨n, hn⟩ := (h3 O1 O).1 (by
      rw [hP1, hO]
      ext z
      rw [h4 z, mul_inv_cancel, map_one]; rfl)
    exact ⟨n.1 * s, ⟨O, quo_mul m1 hn⟩, by rw [map_mul, show π n.1 = 1 from n.2, one_mul]⟩
  · rintro ⟨δ, ⟨O, hO⟩, rfl⟩
    obtain ⟨P, hP⟩ := h2 O
    exact ⟨P, dn hP hP hO⟩

omit [IsScalarTower k M Ω] [Algebra k M] [IsGalois M Ω] [T2Space G] in
theorem mem_range_fixedField_iff_fixed_comap (hs : Function.Surjective π) (h : isFieldOfKernel π T e) (V : Subgroup G) (x : Ω) :
    (∃ y : fx k T.af V, e y = x) ↔ ∀ s ∈ V.comap π, s x = x := by
  constructor
  · rintro ⟨y, rfl⟩ s hs
    rw [← h.2, (tower_mem_fixedField_iff T V y.1).1 y.2 _ hs]
  · intro hx
    obtain ⟨y, rfl⟩ := (h.1 x).2 fun s hs => hx s (show π s ∈ V from hs ▸ V.one_mem)
    refine ⟨⟨y, (tower_mem_fixedField_iff T V y).2 fun d hd => ?_⟩, rfl⟩
    obtain ⟨s, rfl⟩ := hs d
    exact e.injective ((h.2 s y).trans (hx s hd))
end

theorem exists_galois_monoidHom_range_eq_closedSubgroup {M M' Ω : Type} [Field M] [Field M'] [Field Ω] [Algebra M Ω] [Algebra M' Ω] [IsGalois M Ω]
    (W : Subgroup (Ω ≃ₐ[M] Ω)) (hW : IsClosed (W : Set (Ω ≃ₐ[M] Ω)))
    (h : ∀ x, (∃ y, algebraMap M' Ω y = x) ↔ ∀ s ∈ W, s x = x) :
    Algebra.IsAlgebraic M' Ω ∧ ∃ ρ : (Ω ≃ₐ[M'] Ω) →* (Ω ≃ₐ[M] Ω), (∀ γ x, ρ γ x = γ x) ∧ ρ.range = W := by
  have hm : ∀ m : M, algebraMap M Ω m ∈ (algebraMap M' Ω).fieldRange := fun m => (h _).2 fun s _ => s.commutes m
  let j : M →+* M' := (algebraMap M' Ω).rangeRestrictFieldEquiv.symm.toRingHom.comp ((algebraMap M Ω).codRestrict _ hm)
  let _ : Algebra M M' := j.toAlgebra
  have : IsScalarTower M M' Ω := IsScalarTower.of_algebraMap_eq fun m =>
    (congrArg Subtype.val ((algebraMap M' Ω).rangeRestrictFieldEquiv.apply_symm_apply ⟨_, hm m⟩)).symm
  refine ⟨Algebra.IsAlgebraic.tower_top (K := M) M', ⟨⟨fun γ => γ.restrictScalars M, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl,
    le_antisymm ?_ fun s hs => ?_⟩
  · rintro _ ⟨γ, rfl⟩
    obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes (galois_toRingAut_linear_over_constants (k := M) (M := M) (Ω := Ω)).2 W hW γ.toRingEquiv fun z hz => by
      obtain ⟨y, rfl⟩ := (h z).2 hz
      exact γ.commutes y
    have : γ.restrictScalars M = d := AlgEquiv.ext fun z => (DFunLike.congr_fun e z).symm
    exact (this ▸ hd : γ.restrictScalars M ∈ W)
  · exact ⟨{ s.toRingEquiv with commutes' := fun y => (h _).1 ⟨y, rfl⟩ s hs }, rfl⟩

theorem exists_level_quotient_completeCurve_group {p : ℕ} [Fact p.Prime] {k M M' Ω G Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field M'] [Algebra k M']
    [Field Ω] [Algebra k Ω] [Algebra M Ω] [IsScalarTower k M Ω] [Algebra M' Ω] [IsScalarTower k M' Ω] [IsAlgClosure M Ω]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    {S : Finset (Place k M)} {π : (Ω ≃ₐ[M] Ω) →* G} (hπ : CurveSurfaceGroup.Grp p S π) (hG : ProP p G) {T : BranchedGaloisCover k G} {e : T.KK →ₐ[k] Ω} (h : isFieldOfKernel π T e)
    {V : Subgroup G} (hV : IsOpen (V : Set G)) [V.Normal] (hM : ∀ x, (∃ y, algebraMap M' Ω y = x) ↔ ∀ s ∈ V.comap π, s x = x)
    (q : V →* Q) (hqc : Continuous q) (hqs : Function.Surjective q)
    (hk : q.ker = (Subgroup.closure {v : V | ∃ O : Place k T.KK, MapsPlaceTo T.af (v : G) O O}).topologicalClosure) :
    IsAlgClosure M' Ω ∧ ∃ π' : (Ω ≃ₐ[M'] Ω) →* Q, CurveSurfaceGroup.Grp p (∅ : Finset (Place k M')) π' := by
  obtain ⟨hc, hs, hI⟩ := hπ
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : CharZero M' := charZero_of_injective_algebraMap (algebraMap k M').injective
  have : IsGalois M Ω := {}
  obtain ⟨hA, ρ, hρ, hr⟩ := exists_galois_monoidHom_range_eq_closedSubgroup (V.comap π) ((V.isClosed_of_isOpen hV).preimage hc) hM
  have hC : IsAlgClosure M' Ω := ⟨IsAlgClosure.isAlgClosed M, hA⟩
  have : IsGalois M' Ω := {}
  have hρc : Continuous ρ := continuous_of_isLocallyConstant_action (fun a b e => AlgEquiv.ext fun z => DFunLike.congr_fun e z)
    (galois_toRingAut_linear_over_constants (k := k) (M := M) (Ω := Ω)).2 ρ fun z => by
      convert isLocallyConstant_orbit_map₂ (galois_toRingAut_linear_over_constants (k := k) (M := M') (Ω := Ω)).2 z using 2
      exact hρ _ z
  have hm : ∀ γ, (π.comp ρ) γ ∈ V := fun γ => hr.le ⟨γ, rfl⟩
  have hrc : Continuous ((π.comp ρ).codRestrict V hm) := (hc.comp hρc).subtype_mk _
  have hrs : Function.Surjective ((π.comp ρ).codRestrict V hm) := fun v => by
    obtain ⟨s, e⟩ := hs v.1
    obtain ⟨γ, rfl⟩ := hr.ge (show π s ∈ V from e ▸ v.2)
    exact ⟨γ, Subtype.ext e⟩
  refine ⟨hC, q.comp ((π.comp ρ).codRestrict V hm), hqc.comp hrc, hqs.comp hrs, fun γ => ?_⟩
  refine (level_quotient_eq_one_iff_forall_open_normal hG π hs ρ hρc (fun a b e => AlgEquiv.ext fun z => by rw [← hρ, e, hρ]) hV hr
    {δ | ∃ O : Place k Ω, MapsPlaceTo (MulSemiringAction.toRingAut (Ω ≃ₐ[M] Ω) Ω) δ O O} (fun δ hδ c => exists_place_stabilized_conj galois_toRingAut_linear_over_constants.1 hδ c)
    (fun N h1 h2 h3 h4 s hs => (hI s).1 hs N h1 h2 h3 fun P O δ hP hδ => h4 δ ((exists_ine_iff_exists_stable_place δ).1 ⟨P, O, hδ⟩)
      ((hI δ).2 fun _ _ _ _ h5 => h5 P O δ hP hδ))
    _ (fun v => exists_place_stabilizer_lift hc hs h v.1) _ hrc (fun _ => rfl) hrs q hqc hqs hk γ).trans ?_
  refine forall₄_congr fun N _ _ _ => imp_congr_left ⟨fun h5 P O δ _ hδ => h5 δ ?_, fun h5 δ ⟨O, hO⟩ => ?_⟩
  · obtain ⟨O, hO⟩ := (exists_ine_iff_exists_stable_place δ).1 ⟨P, O, hδ⟩
    exact ⟨O, fun z => (hO z).trans (by rw [← hρ]; rfl)⟩
  · obtain ⟨P, O', h6⟩ := (exists_ine_iff_exists_stable_place (k := k) δ).2 ⟨O, fun z => (hO z).trans (by rw [← hρ]; rfl)⟩
    exact h5 P O' δ (Finset.notMem_empty _) h6

theorem levelCompletedGroup_of (F : InF) (hk : allMaximalProPQuotientType) (hq : allQuotientTowerExists) : LevelHasCompletedGroup := by
  intro p _ k _ _ _ M Ω _ _ _ _ _ _ _ G _ _ _ _ _ _ S π n hn hp hι hπ T e V m h hV hN hm hg
  have hG : ProP p G := by
    obtain ⟨_, _, _, -⟩ := hn
    exact ((CurveSurfaceGroup.curveGroupExists_holds p k M Ω S).2.2 G π hπ).1
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨I, hI⟩ : ∃ I, I = (Subgroup.closure {v : V | ∃ O : Place k T.KK, MapsPlaceTo T.af (v : G) O O}).topologicalClosure := ⟨_, rfl⟩
  have hIc : IsClosed (I : Set V) := hI ▸ Subgroup.isClosed_topologicalClosure _
  have : I.Normal := by
    have : (Subgroup.closure {v : V | ∃ O : Place k T.KK, MapsPlaceTo T.af (v : G) O O}).Normal := ⟨fun x hx c => by
      induction hx using Subgroup.closure_induction with
      | mem x hx => exact Subgroup.subset_closure (exists_place_stabilized_conj T.lin.1 hx c.1)
      | one => simp
      | mul x y _ _ a b => simpa using mul_mem a b
      | inv x _ a => simpa [mul_assoc] using inv_mem a⟩
    exact hI ▸ Subgroup.is_normal_topologicalClosure _
  have := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ I hIc
  have hc : Continuous (QuotientGroup.mk' I) := QuotientGroup.continuous_mk
  have hs := QuotientGroup.mk'_surjective I
  have hker := (QuotientGroup.ker_mk' I).trans hI
  obtain ⟨T1, i, he, hr⟩ := hq k (V ⧸ I) G T V _ hV hc hs
  have hF : T1.IsFreeOnPlacesWithGenus m := ⟨genus_fixedField_top_of_genus_fixedField hs he hr (F.gn k) hg, fun P d hP => by
    obtain ⟨v, rfl⟩ := hs d
    obtain ⟨O, hO⟩ := (quo_orb hr hV hc).1 P
    obtain ⟨w, hw, hwm⟩ := quo_up he hr hV hc hO hO hP
    rw [← hw, ← MonoidHom.mem_ker, hker]
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨O, hwm⟩)⟩
  let _ : Algebra (fx k T.af V) Ω := (e.comp (fx k T.af V).val).toRingHom.toAlgebra
  have : IsScalarTower k (fx k T.af V) Ω := IsScalarTower.of_algebraMap_eq fun c => ((e.comp (fx k T.af V).val).commutes c).symm
  obtain ⟨_, π', hπ'⟩ := exists_level_quotient_completeCurve_group (M' := fx k T.af V) hπ hG h hV (mem_range_fixedField_iff_fixed_comap hπ.2.1 h V) _ hc hs hker
  obtain ⟨_, _, _, rfl⟩ := hg
  obtain ⟨α, β, x, hx⟩ := hk p k _ Ω (V ⧸ I) π' ∅ hι hπ'
  exact ⟨V ⧸ I, _, _, inferInstance, inferInstance, inferInstance, inferInstance, _, _, _, _, T1, i,
    ⟨hp, proP_of_surjective_from_openSubgroup hG hV _ hc hs, ClosedSurfaceTowers.Cv.surfSys_of_pre hx hm⟩, hc, hs, hF, ⟨he, hr⟩, hker⟩
end ProPGrothendieck
