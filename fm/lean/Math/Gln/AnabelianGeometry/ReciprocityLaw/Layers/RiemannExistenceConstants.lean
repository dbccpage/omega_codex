import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.RiemannConstants
open AbsoluteGrothendieck Function
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb IsPlaceOverPoint AtI Ine Geo)
open AbsoluteGrothendieck.PuncturedLineGroup (Adm IsInertiaGeneratingTuple Quo IsRestrictionAlongEmbedding RestrictionRespectsInertia Sys AreCanonicalGenerators)
open AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup (asR continuous_geometricRestriction surjective_geometricRestriction admissible_comap_geometricRestriction as_cpt)

section line
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] {m : ℕ}

def IsInertial (y : Fin m → K) (δ : Fin (m + 1) → Geo K Ω) : Prop :=
  (∀ c, ∃ O, IsPlaceOverPoint K O (algebraMap K Ω (y c)) ∧ Ine K O (δ c.castSucc).1) ∧
    ∃ O, AtI K O ∧ Ine K O (δ (Fin.last m)).1

variable [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem exists_inertia_conj {O : ValuationSubring Ω} {ν : Ω ≃ₐ[RatFunc K] Ω} (h : Ine K O ν)
    (g : Ω ≃ₐ[RatFunc K] Ω) : ∃ O', Ine K O' (g * ν * g⁻¹) ∧ (AtI K O → AtI K O') ∧
      ∀ a, IsPlaceOverPoint K O (algebraMap K Ω a) → IsPlaceOverPoint K O' (algebraMap K Ω a) := by
  refine ⟨O.comap (g.symm : Ω →+* Ω), ⟨fun z hz => ?_, fun z => ?_⟩, ?_, ?_⟩
  · simp [h.1 _ (LocalLinesDensityOne.In.cl_alg g.symm hz)]
  · simpa using h.2 (g.symm z)
  · simp [AtI, LocalLinesDensityOne.In.cl_K]
  · simp [IsPlaceOverPoint, ValuationSubring.mem_nonunits_iff_or, LocalLinesDensityOne.In.cl_K]

theorem exists_countable_constants (z : Ω) : ∃ A : Set K, A.Countable ∧ ∀ Ω₀ : Subfield Ω,
    IsAlgClosed Ω₀ → algebraMap (RatFunc K) Ω .X ∈ Ω₀ → (∀ a ∈ A, algebraMap K Ω a ∈ Ω₀) →
    z ∈ Ω₀ := by
  obtain ⟨P, hP, hz⟩ := (IsAlgClosure.isAlgebraic (R := RatFunc K) (K := Ω)).1 z
  refine ⟨⋃ i, Set.range (P.coeff i).num.coeff ∪ Set.range (P.coeff i).denom.coeff,
    Set.countable_iUnion fun _ => (Set.countable_range _).union (Set.countable_range _),
    fun Ω₀ h₀ hX hA => PuncturedLineGroup.CoverDescent₂.mem_of_isAlgClosed_subfield_of_root Ω₀ h₀ (P.map (algebraMap _ Ω)) (Polynomial.map_ne_zero hP)
      (fun i => ?_) z (by simpa using hz)⟩
  have key (q : Polynomial K) (hq : ∀ j, algebraMap K Ω (q.coeff j) ∈ Ω₀) :
      algebraMap (RatFunc K) Ω (algebraMap _ _ q) ∈ Ω₀ := by
    rw [q.as_sum_support_C_mul_X_pow, map_sum, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    exact mul_mem (hq j) (pow_mem hX j)
  rw [Polynomial.coeff_map, ← (P.coeff i).num_div_denom, map_div₀]
  exact div_mem (key _ fun j => hA _ (Set.mem_iUnion.2 ⟨i, .inl ⟨j, rfl⟩⟩))
    (key _ fun j => hA _ (Set.mem_iUnion.2 ⟨i, .inr ⟨j, rfl⟩⟩))

variable [CharZero K]

section restriction
variable {k Ω₀ : Type} [Field k] [CharZero k] [Algebra k K] [Field Ω₀] [Algebra k Ω₀]
  [Algebra (RatFunc k) Ω₀] [IsScalarTower k (RatFunc k) Ω₀] [IsAlgClosure (RatFunc k) Ω₀]
  {ι : Kb k →+* Ω₀} {ι' : Kb k →+* Ω} {J : Ω₀ →+* Ω}
  {res : (Ω ≃ₐ[RatFunc K] Ω) →* (Ω₀ ≃ₐ[RatFunc k] Ω₀)} {y : Fin m → k}

theorem exists_lift_inertia (h : IsRestrictionAlongEmbedding ι ι' J res) (h' : RestrictionRespectsInertia ι ι' J res) {ε : ℕ+ → Kb k}
    (hε : Sys fun n => ι (ε n)) {ν : Fin (m + 1) → Geo k Ω₀}
    (hν : AreCanonicalGenerators k y (fun n => ι (ε n)) ν) :
    ∃ δ, IsInertial (fun c => algebraMap k K (y c)) δ ∧ asR h ∘ δ = ν := by
  have hε' : Sys fun n => ι' (ε n) := by
    simp only [← h.cst]
    exact ⟨fun n => (hε.1 n).map_of_injective J.injective, fun a b => by rw [← map_pow, hε.2]⟩
  have finite (c : Fin m) : ∃ δ : Geo K Ω, asR h δ = ν c.castSucc ∧
      ∃ O, IsPlaceOverPoint K O (algebraMap K Ω (algebraMap k K (y c))) ∧ Ine K O δ.1 := by
    obtain ⟨μ, hμ⟩ := (GenusZeroProLGluing.canonical_generators_exist_conj K Ω _ (algebraMap k K (y c)) hε'.1 hε'.2).1
    obtain ⟨g, hg, e⟩ := (GenusZeroProLGluing.canonical_generators_exist_conj k Ω₀ _ (y c) hε.1 hε.2).2 _ _ (h'.can ε _ μ hμ) (hν.1 c)
    obtain ⟨g, -, rfl⟩ := h.onto g hg
    obtain ⟨O, hO, hI, -⟩ := hμ
    obtain ⟨O', hI', -, hO'⟩ := exists_inertia_conj hI g
    rw [← map_inv, ← map_mul, ← map_mul] at e
    exact ⟨⟨_, hI'.1⟩, Subtype.ext e.symm, O', hO' _ hO, hI'⟩
  obtain ⟨d, hd, hd'⟩ : ∃ δ : Geo K Ω, asR h δ = ν (.last m) ∧ ∃ O, AtI K O ∧ Ine K O δ.1 := by
    obtain ⟨O, μ, hO, hI, -, hr⟩ := LocalLinesDensityOne.In.exists_canonical_inertia_generator_at_infinity (K := K) hε'.1 hε'.2
    obtain ⟨g, hg, e⟩ :=
      GenusZeroProLGluing.generators_at_infinity_conj k Ω₀ _ hε.1 hε.2 _ _ (h'.canI ε μ ⟨O, hO.1, hO.2, hI, hr⟩) hν.2
    obtain ⟨g, -, rfl⟩ := h.onto g hg
    obtain ⟨O', hI', hO', -⟩ := exists_inertia_conj hI g
    rw [← map_inv, ← map_mul, ← map_mul] at e
    exact ⟨⟨_, hI'.1⟩, Subtype.ext e.symm, O', hO' hO, hI'⟩
  choose δ hδ hδ' using finite
  exact ⟨Fin.snoc δ d, ⟨by simpa using hδ', by simpa using hd'⟩,
    funext (Fin.lastCases (by simpa using hd) (by simpa using hδ))⟩

theorem admissible_map (h : IsRestrictionAlongEmbedding ι ι' J res) (h' : RestrictionRespectsInertia ι ι' J res) {V : Subgroup (Geo K Ω)}
    (hV : Adm K (fun c => algebraMap k K (y c)) V) : Adm k y (V.map (asR h)) := by
  have := as_cpt (K := K) (Ω := Ω)
  have hN := hV.1.map _ (surjective_geometricRestriction h)
  refine ⟨hN, ?_, fun δ hδ => ?_⟩
  · exact ((continuous_geometricRestriction h).isClosedMap.isQuotientMap (continuous_geometricRestriction h) (surjective_geometricRestriction h)).isOpen_preimage.1
      (Subgroup.isOpen_mono (V.le_comap_map (asR h)) hV.2.1)
  · obtain ⟨γ, hγ, g, hg, e⟩ := h'.up m y δ hδ
    have : ⟨g, hg⟩ * δ * ⟨g, hg⟩⁻¹ ∈ V.map (asR h) :=
      ⟨⟨γ, (PuncturedLineGroup.LineFundamentalGroup.as_out hγ).1⟩, hV.2.2 _ hγ, Subtype.ext e⟩
    simpa using hN.mem_comm this

variable (K Ω) in
theorem exists_generators_over_subfield [Countable k] (hy : Injective y) :
    Quo K Ω (fun c => algebraMap k K (y c)) ∧ ∃ (F : Subfield Ω) (δ : _), IsAlgClosed F ∧
      algebraMap (RatFunc K) Ω .X ∈ F ∧ (∀ a, algebraMap K Ω (algebraMap k K a) ∈ F) ∧
      IsInertial (fun c => algebraMap k K (y c)) δ ∧
      ∀ V, Adm K (fun c => algebraMap k K (y c)) V → (∀ γ : Geo K Ω, (∀ z ∈ F, γ.1 z = z) → γ ∈ V) →
        (List.ofFn δ).prod ∈ V ∧ Subgroup.closure (Set.range δ) ⊔ V = ⊤ := by
  have := LocalLinesDensityOne.LineInertia.isAlgClosed_of_isAlgClosure_ratFunc K Ω
  let Ω₀ := AlgebraicClosure (RatFunc k)
  obtain ⟨ι', hι'⟩ : ∃ ι' : Kb k →+* Ω, GenusZeroProLGluing.IsEmbeddingOverBase K ι' :=
    let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
    ⟨(IsAlgClosed.lift : Kb k →ₐ[k] Ω).toRingHom, AlgHom.commutes _⟩
  obtain ⟨J, res, h, h'⟩ := PuncturedLineGroup.line_restriction_holds k Ω₀ LocalLinesDensityOne.In.rsι K Ω ι' LocalLinesDensityOne.In.constantsEmbedding_algebraMap hι'
  obtain ⟨⟨ν, hν⟩, hQ⟩ :=
    PuncturedLineGroup.puncturedLine_TQ_holds k Ω₀ m y (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum) hy
  obtain ⟨ζ, ν, hζ, hν, hcan⟩ := PuncturedLineGroup.canonical_generators_holds₂ k Ω₀ m y ν hy hν
  choose ε hε using fun n : ℕ+ =>
    LocalLinesDensityOne.In.exists_constantsEmbedding_eq (K := k) (z := ζ n) (.of_pow n.pos ((hζ.1 n).pow_eq_one ▸ isAlgebraic_one))
  obtain rfl := funext hε
  obtain ⟨δ, hδ, rfl⟩ := exists_lift_inertia h h' hζ hcan
  refine ⟨fun G _ _ g hg => ?_, J.fieldRange, δ, .of_ringEquiv Ω₀ _ J.rangeRestrictFieldEquiv,
    ⟨_, h.mapCoordinate⟩, fun a => ⟨_, (h.cst _).trans (hι' a)⟩, hδ, fun V hV hfix => ?_⟩
  · obtain ⟨q, hq, hker⟩ := hQ G g hg
    exact ⟨q.comp (asR h), hq.comp (surjective_geometricRestriction h), admissible_comap_geometricRestriction h h' hker⟩
  have hker : (asR h).ker ≤ V := fun γ hγ => hfix γ <| by
    rintro _ ⟨z, rfl⟩
    rw [← h.eqv, show res γ = 1 from congrArg Subtype.val (MonoidHom.mem_ker.1 hγ)]
    rfl
  obtain ⟨hprod, hgen⟩ := hν.2.2 _ (admissible_map h h' hV)
  constructor
  · rwa [← Subgroup.comap_map_eq_self hker, Subgroup.mem_comap, map_list_prod, List.map_ofFn]
  · rw [← Subgroup.comap_map_eq_self (hker.trans le_sup_right), Subgroup.map_sup,
      MonoidHom.map_closure, ← Set.range_comp, hgen, Subgroup.comap_top]

end restriction

omit [CharZero K] in
theorem exists_countable_subfield {A : Set K} (hA : A.Countable) (y : Fin m → K) :
    ∃ (k : Subfield K) (y₀ : Fin m → k), Countable k ∧ A ⊆ k ∧ y = fun c => algebraMap k K (y₀ c) :=
  ⟨.closure (A ∪ Set.range y), fun c => ⟨y c, Subfield.subset_closure (.inr ⟨c, rfl⟩)⟩,
    Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans
      (max_le (hA.union (Set.countable_range y)).le_aleph0 le_rfl)),
    fun _ h => Subfield.subset_closure (.inl h), rfl⟩

variable {y : Fin m → K}

theorem exists_generators_cover (hy : Injective y) {V : Subgroup (Geo K Ω)} (hV : Adm K y V) :
    ∃ δ : Fin (m + 1) → Geo K Ω, Subgroup.closure (Set.range δ) ⊔ V = ⊤ := by
  obtain ⟨U, hU, hUV⟩ := (mem_nhds_induced _ _ _).1 (hV.2.1.mem_nhds V.one_mem)
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  let b := Module.finBasis (RatFunc K) E
  choose A hA hmem using fun i => exists_countable_constants (K := K) (b i : Ω)
  obtain ⟨k, y, _, hk, rfl⟩ := exists_countable_subfield (Set.countable_iUnion hA) y
  obtain ⟨-, F, δ, hF, hX, hc, -, h⟩ := exists_generators_over_subfield K Ω (y := y) (.of_comp hy)
  refine ⟨δ, (h V hV fun γ hγ => hUV (hE fun x => ?_)).2⟩
  have : γ.1.toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap := b.ext fun i =>
    hγ _ (hmem i F hF hX fun a ha => hc ⟨a, hk (Set.mem_iUnion.2 ⟨i, ha⟩)⟩)
  exact LinearMap.congr_fun this x

theorem exists_generators (hy : Injective y) : ∃ δ : Fin (m + 1) → Geo K Ω,
    ∀ V, Adm K y V → Subgroup.closure (Set.range δ) ⊔ V = ⊤ := by
  have := as_cpt (K := K) (Ω := Ω)
  let T (V : {V : Subgroup (Geo K Ω) // Adm K y V}) : Set (Fin (m + 1) → Geo K Ω) :=
    {δ | Subgroup.closure (Set.range δ) ⊔ V.1 = ⊤}
  have : Nonempty {V : Subgroup (Geo K Ω) // Adm K y V} :=
    ⟨⊤, inferInstance, isOpen_univ, fun _ _ => trivial⟩
  have closed (V) : IsClosed (T V) := by
    have := V.2.1
    have := QuotientGroup.discreteTopology V.2.2.1
    let q := QuotientGroup.mk' V.1
    have e : T V = (q ∘ ·) ⁻¹' {x | (Subgroup.closure (Set.range x)).comap q = ⊤} := by
      simp only [T, q, Set.preimage_ofPred_eq, Set.range_comp, ← MonoidHom.map_closure,
        Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    exact e ▸ (isClosed_discrete _).preimage
      (continuous_pi fun i => QuotientGroup.continuous_mk.comp (continuous_apply i))
  obtain ⟨δ, hδ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
    (fun ⟨V, _, hV, hV'⟩ ⟨W, _, hW, hW'⟩ =>
      ⟨⟨V ⊓ W, inferInstance, hV.inter hW, fun δ h => ⟨hV' δ h, hW' δ h⟩⟩,
        fun _ => eq_top_mono (sup_le_sup_left inf_le_left _),
        fun _ => eq_top_mono (sup_le_sup_left inf_le_right _)⟩)
    (fun V => exists_generators_cover hy V.2) (fun V => (closed V).isCompact) closed
  exact ⟨δ, fun V hV => Set.mem_iInter.1 hδ ⟨V, hV⟩⟩

theorem exists_presentation_line [IsAlgClosed K] (hy : Injective y) {G : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] {π : Geo K Ω →* G} (hπ : PuncturedLineGroup.Grp K y π) :
    ∃ ζ ν, Sys ζ ∧ AreCanonicalGenerators K y ζ ν ∧ ProfiniteSurfaceGroupLocal.PreAll Fin.elim0 Fin.elim0 fun c => π (ν c) := by
  classical
  obtain ⟨T, hT⟩ := exists_generators (Ω := Ω) hy
  obtain ⟨k, y, _, -, rfl⟩ := exists_countable_subfield Set.countable_empty y
  obtain ⟨hQ, F, δ, hF, hX, hc, hδ, h⟩ := exists_generators_over_subfield K Ω (y := y) (.of_comp hy)
  obtain ⟨ζ, ν, hζ, hν, hcan⟩ := PuncturedLineGroup.canonical_generators_holds₂ K Ω m _ δ hy ⟨hδ.1, hδ.2, fun V hV => h V hV <|
    PuncturedLineGroup.cover_descent_holds K Ω m _ F (Finset.univ.image T) hF hX (fun c => hc (y c))
      (by simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hT) V hV⟩
  exact ⟨ζ, ν, hζ, hcan, PuncturedLineGroup.LineFundamentalGroup.as_pre _
    (PuncturedLineGroup.LineFundamentalGroup.as_prod hπ.1 (fun δ h => (hπ.2.2 δ).2 (PuncturedLineGroup.LineFundamentalGroup.as_out h)) hν)
    (PuncturedLineGroup.LineFundamentalGroup.freeAll_castSucc_of_tup PuncturedLineGroup.homomorphism_count_holds hπ hν hQ)⟩

end line

open AbsoluteGrothendieck.CurveGroupType in
theorem exists_presentation {k M G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M]
    [IsScalarTower k (RatFunc k) M] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {n : ℕ}
    {p : Fin n → ResiduesAndForms.C.Res.Place k M} {S : Finset (ResiduesAndForms.C.Res.Place k M)} {ρ : ClassGroupPTorsion.GaM M →* G}
    (hp : Lists p S) (hρ : IsUnramifiedOutsideGroup S ρ) :
    ∃ (a b : Fin (FunctionFieldAdelesRiemannRoch.gen k M) → G) (c : Fin n → G), ProfiniteSurfaceGroupLocal.PreAll a b c ∧ GeneratesInertiaImages p ρ c := by
  classical
  obtain ⟨D, S', hS, hD⟩ := (CurveSurfaceGroup.w86_Lay k M).1 S
  have hurwitz := (CurveSurfaceGroup.w86_Lay k M).2 D S' hD
  let y : Fin D.card → k := fun c => D.equivFin.symm c
  have hy : Injective y := Subtype.val_injective.comp D.equivFin.symm.injective
  have hyD (a : k) : a ∈ D ↔ ∃ c, y c = a :=
    ⟨fun h => ⟨D.equivFin ⟨a, h⟩, by simp [y]⟩, fun ⟨c, h⟩ => h ▸ (D.equivFin.symm c).2⟩
  have : IsAlgClosure (RatFunc k) (AlgebraicClosure M) := ⟨inferInstance, .trans _ M _⟩
  obtain ⟨F, _, _, _, _, _, _, π, hπ⟩ := PuncturedLineGroup.line_groupProperty_holds k (AlgebraicClosure M) _ y
  obtain ⟨ζ, ν, hζ, hν, hF⟩ := exists_presentation_line hy hπ
  obtain ⟨U, ρ', hU, index, hπρ, hρ'⟩ := openSubgroupOfLine_holds k M F _ y D S' π hD hyD hπ
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  obtain ⟨n', p', hp', hS', rfl, card⟩ := SurfaceGroupStructure.as_list p S S' hp.1 hp.2 hS
  obtain ⟨cb, tb, hlist, hins⟩ := placesDoubleCosets_holds k M F _ y S' π ζ ν U ρ' _ p' hy
    (fun V => by simp only [hD.2.1, hyD, exists_exists_eq_and]) hπ.1 hπ.2.1 hζ hν hU hπρ ⟨hp', hS'⟩
  obtain ⟨g, a, b, c, hc, habc, euler⟩ := openSubgroupHasType_holds F 0 _ _ _ _ U _ cb tb (by omega) hF hU hlist
  obtain rfl : g = FunctionFieldAdelesRiemannRoch.gen k M := by
    rw [index, card] at euler
    zify [show 1 ≤ D.card from one_le_two.trans hD.1] at hurwitz euler ⊢
    linarith
  obtain ⟨q, -, hq, h⟩ := openCurveCuspQuotient_holds k M G U S S' ρ ρ' n n' p' c hρ hρ' ⟨hp', hS'⟩ hp (hins c hc)
  exact ⟨_, _, _, quotientByCuspInertia_holds U G _ n n' a b c q habc hq, h⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Layers.RiemannConstants
