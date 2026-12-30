import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Descent.CofinalSubgroups

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
theorem tower_of_stable_field_constantExtension {k0 k Q E : Type} [Field k0] [CharZero k0] [IsAlgClosed k0] [Field k] [CharZero k] [IsAlgClosed k]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Field E] [Algebra k0 E] (ι : k0 →+* k) (T : BranchedGaloisCover k Q) (J : E →+* T.KK) (hJ : Cx ι J) (af : Q →* RingAut E)
    (he : ∀ d z, J (af d z) = T.af d (J z)) (x : E) (hx : Transcendental k0 x) (hf : ∀ d, af d x = x)
    (ha : Algebra.IsAlgebraic k0⟮x⟯ E) :
    ProfiniteSurfaceGroupLocal.Lin k0 af ∧ Function.Injective af ∧ (∃ n, IsFunctionFieldOfGenus k0 (fx k0 af ⊤) n) ∧
      ∃ S : Finset (Place k0 E), ∀ (O : Place k0 E) (d : Q), d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O0 O := by
  classical
  have hl : ProfiniteSurfaceGroupLocal.Lin k0 af := by
    refine ⟨fun d c => J.injective (by rw [he, hJ.cst, T.lin.1]), fun z => ?_⟩
    convert T.lin.2 (J z) using 3
    rw [← he, J.injective.eq_iff]
  have hi : Function.Injective af := (injective_iff_map_eq_one _).2 fun d hd => by
    refine T.inj (RingEquiv.ext fun z => ?_)
    have : adjoin k (Set.range J) ≤
        (RingHom.eqLocusField (T.af d : T.KK →+* T.KK) (RingHom.id _)).toIntermediateField (T.lin.1 d) :=
      adjoin_le_iff.2 (by
        rintro _ ⟨w, rfl⟩
        exact (he d w).symm.trans (by rw [hd]; rfl))
    rw [map_one]
    exact this (hJ.gen.ge mem_top)
  obtain ⟨n, hn⟩ := T.curveCondition
  refine ⟨hl, hi, ?_, ?_⟩
  · have hg := (constantExtensionFixedField_holds k0 k Q ι E T.KK J hJ af T.af hl T.lin.1 he).2 ⊤
    obtain ⟨s, hs⟩ := gal_fg hn
    have H : ∀ y : s, ∃ t : Finset E, (t : Set E) ⊆ fx k0 af ⊤ ∧ y.1 ∈ adjoin k (J '' t) := fun y => by
      obtain ⟨u, hu, hy⟩ := exists_finset_of_mem_adjoin ((hs.trans hg).le (subset_adjoin k _ y.2))
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hu
      exact ⟨t, ht, by rwa [Finset.coe_image] at hy⟩
    choose t ht hy using H
    refine exists_genus_adjoin_insert_finset x hx ha (Finset.univ.biUnion t) _ (le_antisymm (fun z hz => ?_) (adjoin_le_iff.2 ?_))
    · rw [← (constantExtension_subfield k0 k ι E T.KK J hJ _).1]
      have h1 : J z ∈ adjoin k (s : Set T.KK) := (hs.trans hg).ge (subset_adjoin k _ ⟨z, hz, rfl⟩)
      refine (adjoin_le_iff.2 fun y hy' => adjoin.mono k _ _ (Set.image_mono fun w hw => ?_) (hy ⟨y, hy'⟩) : _ ≤ _) h1
      exact subset_adjoin k0 _ (Or.inr (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hw⟩)))
    · rintro w (rfl | hw)
      · exact subset_adjoin k0 _ fun d _ => hf d
      · obtain ⟨y, -, hw⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hw)
        exact ht y hw
  · obtain ⟨y, -, -, hy⟩ := (finiteOrbitsTranscendenceOne_holds k Q T.KK T.af T.lin).2.2 n hn
    have r1 : AllPlacesRational k0 E := rational_residue_of_isAlgebraic k0 E x ha
    have r2 : AllPlacesRational k T.KK := rational_residue_of_isAlgebraic k _ y hy
    choose up hup hu using constantExtension_existsUnique_place k0 k ι E T.KK J hJ r1
    have hF := constantExtension_ramification k0 k Q ι E T.KK J hJ af T.af r1 r2 hl T.lin hi he
    have hinj : Function.Injective up := fun O O' h => Subtype.ext (by rw [← hup O, h, hup])
    obtain ⟨S, hS⟩ := T.ram
    refine ⟨S.preimage up hinj.injOn, fun O d hd hm => ?_⟩
    have hm' := ((hF d).2 O O _ _ (hup O) (hup O)).1 hm
    obtain ⟨P, hP, f, h⟩ := hS _ d hd hm'
    obtain ⟨O0, h0⟩ := (hF (f⁻¹ * (d * f))).1 P (fun e => hd (by simpa [inv_mul_eq_one] using e))
      (ram_mul (ram_mul h hm') (ram_inv h))
    exact ⟨O0, Finset.mem_preimage.2 (hu O0 P h0 ▸ hP), f, ((hF f).2 O0 O P _ h0 (hup O)).2 h⟩
theorem auxiliaryHypothesis₂ : CurvesBelowTowersStatements.ConstantDescentSecondProperty := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b hS T
  obtain ⟨n, hn⟩ := T.curveCondition
  obtain ⟨x, hxf, hx, ha⟩ := (finiteOrbitsTranscendenceOne_holds k Q T.KK T.af T.lin).2.2 n hn
  have hxf' := (tower_mem_fixedField_top_iff T x).1 hxf
  obtain ⟨C, hC, hO, hU⟩ := exists_countable_cofinal_open_subgroups p a b hS
  have H : ∀ N : C, ∃ s : Finset T.KK, adjoin k (s : Set T.KK) = fx k T.af N.1 := fun N => by
    obtain ⟨m, hm⟩ := ((ga_holds₂ k Q T).2.1 N.1 (hO _ N.2)).1
    exact gal_fg hm
  choose s hs using H
  choose A hA hA' using fun z => exists_countable_isAlgebraic_adjoin_subfield x z (ha.isAlgebraic z)
  have := hC.to_subtype
  refine ⟨x, ⋃ N, ⋃ z : s N, A z, Set.countable_iUnion fun N => Set.countable_iUnion fun z => hA _, fun k0 _ h0 => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField k0 T.KK, ∀ z, z ∈ E ↔ IsAlgebraic k0⟮x⟯ z :=
    ⟨(algebraicClosure k0⟮x⟯ T.KK).restrictScalars k0, fun z => mem_algebraicClosure_iff⟩
  have hk : ∀ τ : T.KK →+* T.KK, τ x = x → (∀ c, ∃ e, τ (algebraMap k0 _ c) = algebraMap k0 _ e) → ∀ z ∈ E, τ z ∈ E :=
    fun τ h1 h2 z hz => (hE _).2 (isAlgebraic_adjoin_map_of_fixed x τ h1 h2 z ((hE z).1 hz))
  have hst : ∀ d, ∀ z ∈ E, T.af d z ∈ E := fun d => hk (T.af d : T.KK →+* T.KK) (hxf' d) fun c => ⟨c, T.lin.1 d c⟩
  let x0 : E := ⟨x, (hE x).2 (isAlgebraic_algebraMap (⟨x, mem_adjoin_simple_self k0 x⟩ : k0⟮x⟯))⟩
  have ha0 : Algebra.IsAlgebraic k0⟮x0⟯ E := ⟨fun z => isAlgebraic_adjoin_of_algHom E.val x0 z ((hE z.1).1 z.2)⟩
  let J : E →+* T.KK := algebraMap E T.KK
  have hg : adjoin k (Set.range J) = ⊤ := eq_top_iff.2 fun z _ => by
    let U : Subgroup Q := (MulAction.stabilizer (RingAut T.KK) z).comap T.af
    obtain ⟨N, hN, hle⟩ := hU U (T.lin.2 z)
    have h1 : z ∈ adjoin k (s ⟨N, hN⟩ : Set T.KK) := (hs ⟨N, hN⟩).ge ((tower_mem_fixedField_iff T N z).2 fun d hd => hle hd)
    refine adjoin.mono k _ _ (fun w hw => ?_) h1
    refine ⟨⟨w, (hE w).2 (hA' w k0 fun c hc => h0 ?_)⟩, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨N, hN⟩, Set.mem_iUnion.2 ⟨⟨w, hw⟩, hc⟩⟩
  have hJ : Cx k0.subtype J := constantExtensionLinearDisjoint_holds₂ k0 k k0.subtype E T.KK J x0 (fun _ => rfl) hg ha0 hx
  have hx0 : Transcendental k0 x0 := fun h => hx (h.ringHom_of_comp_eq k0.subtype J k0.subtype.injective rfl)
  obtain ⟨h1, h2, h3, h4⟩ := tower_of_stable_field_constantExtension k0.subtype T J hJ (gal_res T.af E hst) (fun _ _ => rfl) x0 hx0
    (fun d => Subtype.ext (hxf' d)) ha0
  refine ⟨{ KK := E, af := gal_res T.af E hst, lin := h1, inj := h2, curveCondition := h3, ram := h4 }, J, ⟨hJ.cst, fun _ _ => rfl, hg⟩,
    fun τ σ0 e1 e2 => ?_⟩
  have k1 := hk (τ : T.KK →+* T.KK) e1 fun c => ⟨σ0 c, e2 c⟩
  have k2 := hk (τ.symm : T.KK →+* T.KK) (τ.symm_apply_eq.2 e1.symm) fun c => ⟨σ0.symm c, τ.symm_apply_eq.2 (by
    have := e2 (σ0.symm c)
    rw [σ0.apply_symm_apply] at this
    exact this.symm)⟩
  exact ⟨{ toFun := fun z => ⟨τ z.1, k1 z.1 z.2⟩
           invFun := fun z => ⟨τ.symm z.1, k2 z.1 z.2⟩
           left_inv := fun z => Subtype.ext (τ.symm_apply_apply z.1)
           right_inv := fun z => Subtype.ext (τ.apply_symm_apply z.1)
           map_mul' := fun y z => Subtype.ext (map_mul τ y.1 z.1)
           map_add' := fun y z => Subtype.ext (map_add τ y.1 z.1) }, fun _ => rfl⟩
end ProPGrothendieck
