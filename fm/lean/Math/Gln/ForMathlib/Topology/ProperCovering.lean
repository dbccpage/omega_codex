import Gln.ForMathlib.Compatibility02.Lemmas

open Filter Set Topology

variable {X E E' : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace E'] {p : X → E} {s : Set E}

theorem IsLocallyInjective.isLocalHomeomorph (inj : IsLocallyInjective p)
    (continuous : Continuous p) (isOpenMap : IsOpenMap p) : IsLocalHomeomorph p := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x ↦ ?_
  obtain ⟨N, isOpen, mem, injOn⟩ := inj x
  exact ⟨N, isOpen.mem_nhds mem, .of_continuous_injective_isOpenMap
    (continuous.comp continuous_subtype_val) injOn.injective
    (isOpenMap.comp isOpen.isOpenMap_subtype_val)⟩

theorem IsLocalHomeomorph.isCoveringMapOn_of_isProperMap [T2Space X] (hp : IsLocalHomeomorph p)
    (isOpen : IsOpen s) (mem : ∀ x, p x ∈ s) (proper : IsProperMap (s.codRestrict p mem)) :
    IsCoveringMapOn p s := by
  have locally : IsLocalHomeomorph (s.codRestrict p mem) := .of_comp (g := Subtype.val) hp
    isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph proper.continuous
  have finite (y) : (s.codRestrict p mem ⁻¹' {y}).Finite :=
    (proper.isCompact_preimage isCompact_singleton).finite <|
      locally.isLocalHomeomorphOn.isDiscrete_of_image
        (subsingleton_singleton.anti (image_preimage_subset ..)).isDiscrete
  exact .of_isCoveringMap_subtype isOpen _ <| isCoveringMap_iff_isCoveringMapOn_univ.2 <|
    proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ ↦ finite y)
      locally.isLocalHomeomorphOn

theorem IsSeparatedMap.t2Space [T2Space E] (sep : IsSeparatedMap p) (hp : Continuous p) :
    T2Space X where
  t2 x y hxy := by
    by_cases same_fiber : p x = p y
    · exact sep x y same_fiber hxy
    · exact separated_by_continuous hp same_fiber

theorem IsCoveringMapOn.isLocalHomeomorph (hp : IsCoveringMapOn p s)
    (mem : ∀ x, p x ∈ s) : IsLocalHomeomorph p :=
  isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (hp.isLocalHomeomorphOn.mono fun x _ ↦ mem x)

theorem IsEvenlyCovered.of_lifts [PreconnectedSpace E'] (hp : IsLocalHomeomorph p)
    (sep : IsSeparatedMap p) {e : E' → E} (he : IsOpenEmbedding e)
    (lifts : ∀ x w, p x = e w → ∃ σ : C(E', X), p ∘ σ = e ∧ σ w = x) (w : E') :
    IsEvenlyCovered p (e w) (p ⁻¹' {e w}) := by
  let I := {σ : C(E', X) // p ∘ σ = e}
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have above (σ : I) (v) : p (σ.1 v) = e v := congrFun σ.2 v
  let T (v : E' × I) : p ⁻¹' range e := ⟨v.2.1 v.1, v.1, (above ..).symm⟩
  have injective : T.Injective := fun (v, σ) (v', τ) eq ↦ by
    obtain rfl : v = v' := he.injective (by simpa only [T, above] using congr(p $eq))
    have same : ⇑σ.1 = τ.1 := sep.eq_of_comp_eq hp.isLocallyInjective σ.1.continuous τ.1.continuous
      (σ.2.trans τ.2.symm) v congr($eq)
    exact Prod.ext rfl (Subtype.ext (DFunLike.coe_injective same))
  have surjective : T.Surjective := fun ⟨x, v, hx⟩ ↦ by
    obtain ⟨σ, hσ, rfl⟩ := lifts x v hx.symm
    exact ⟨(v, ⟨σ, hσ⟩), rfl⟩
  have continuous : Continuous T :=
    continuous_prod_of_discrete_right.2 fun σ ↦ σ.1.continuous.subtype_mk _
  have isOpenMap : IsOpenMap T := isOpenMap_prod_of_discrete_right.2 fun ⟨σ, hσ⟩ ↦
    have composite : IsLocalHomeomorph (p ∘ σ) := hσ ▸ he.isLocalHomeomorph
    (composite.of_comp hp σ.continuous).isOpenMap.subtype_mk _
  let T' := IsHomeomorph.homeomorph T ⟨continuous, isOpenMap, injective, surjective⟩
  have base (x) : e (T'.symm x).1 = p x := (above ..).symm.trans congr(p $(T'.apply_symm_apply x))
  exact to_isEvenlyCovered_preimage
    ⟨‹_›, range e, ⟨w, rfl⟩, he.isOpen_range, he.isOpen_range.preimage hp.continuous,
    T'.symm.trans (he.toHomeomorph.prodCongr (.refl I)), base⟩

theorem IsCoveringMapOn.exists_continuousOn_lift {T : Type*} [TopologicalSpace T]
    [LocallyPathConnectedSpace T] (hp : IsCoveringMapOn p s) {U : Set T} (isOpen : IsOpen U)
    [SimplyConnectedSpace U] {f : T → E} (hf : ContinuousOn f U) (maps : MapsTo f U s) {a : T}
    (ha : a ∈ U) {y : X} (hy : p y = f a) :
    ∃ τ : T → X, ContinuousOn τ U ∧ (∀ x ∈ U, p (τ x) = f x) ∧ τ a = y := by
  have := isOpen.locallyPathConnectedSpace
  obtain ⟨t, ⟨through, lifts⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩ (a₀ := ⟨a, ha⟩) hy fun x ↦ maps x.2
  obtain ⟨τ, τ_eq⟩ : ∃ τ : T → X, ∀ x : U, τ x = t x :=
    ⟨Function.extend Subtype.val t fun _ ↦ y, Subtype.val_injective.extend_apply _ _⟩
  refine ⟨τ, ?_, fun x hx ↦ ?_, (τ_eq ⟨a, ha⟩).trans through⟩
  · exact continuousOn_iff_continuous_domRestrict.2 (t.continuous.congr fun x ↦ (τ_eq x).symm)
  · rw [τ_eq ⟨x, hx⟩]
    exact congrFun lifts ⟨x, hx⟩
