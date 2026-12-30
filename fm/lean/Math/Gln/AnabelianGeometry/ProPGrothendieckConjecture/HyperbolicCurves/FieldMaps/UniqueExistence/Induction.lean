import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.UniqueExistence.DecompositionGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.UniqueExistence.OpenCase

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {K K1 Ω Ω' E : Type} [Field K] [CharZero K] [Field K1] [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']
    [Algebra K K1] [Algebra K1 Ω] [Algebra K Ω] [IsScalarTower K K1 Ω] [Algebra K Ω'] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [T2Space E] {L : IntermediateField K1 Ω} {L' : IntermediateField K Ω'} {C' : Set (ValuationSubring L')}
    {e : algebraicClosure K Ω' →ₐ[K] Ω} {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E}
theorem geometric_image_trivial_or_isOpen₂ (gs : SubPadicGaloisFieldClass) (t : nrT p C' j) (h : nrH e φ j) (cv : ProPGrothendieck.Cv L ∅) : (∃ C, ProPGrothendieck.Cv L C ∧ ∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) ∧
    ((∀ s ∈ ProPGrothendieck.Ge L, φ s = 1) ∨ IsOpen (((ProPGrothendieck.Ge L).map φ).subgroupOf ((ProPGrothendieck.Ge L').map j) : Set ((ProPGrothendieck.Ge L').map j))) := by
  classical
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have := cv.2.2.2.1
  obtain ⟨_, _, hP, hB, -⟩ := geometric_image_proP_and_infinite gs t
  have le : (ProPGrothendieck.Ge L).map φ ≤ (ProPGrothendieck.Ge L').map j := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨u, hu⟩ := t.js (φ s)
    refine ⟨u, (hm_mem u).2 fun x hx => ?_, hu⟩
    have h1 := h.cmp s u hu.symm ⟨x, mem_algebraicClosure_iff.2 hx⟩ ⟨u x, mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply₂ u hx)⟩ rfl
    rw [(hm_mem s).1 hs _ (((Algebra.IsAlgebraic.isAlgebraic _).algHom e).tower_top K1)] at h1
    exact congrArg Subtype.val (e.toRingHom.injective h1)
  have := isGalois_of_isAlgClosed_of_charZero L
  have := t.cv.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero L'
  have : CompactSpace E := t.js.compactSpace t.jc
  have ine : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K1 V → ∀ u : ProPGrothendieck.Ge L, (∀ x ∈ V, V.valuation (u.1 x - x) < 1) → φ u = 1 := fun V v u m => by
    have := Ge_normal₃ L
    have := finiteIndex_sup_valuationPreservingSubgroup cv v
    have := φ.range.quotient_finite_of_isOpen h.po
    have : ((ProPGrothendieck.Ge L ⊔ valuationPreservingSubgroup V.valuation L).map φ).FiniteIndex := ⟨by
      rw [Subgroup.index_map]
      exact mul_ne_zero (Subgroup.finiteIndex_of_le le_sup_left).1 Subgroup.index_ne_zero_of_finite⟩
    refine t.yb ((ProPGrothendieck.Ge L ⊔ valuationPreservingSubgroup V.valuation L).map φ) (Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_) _ (le ⟨u, u.2, rfl⟩) ?_
    · rw [Subgroup.coe_map, Subgroup.normal_mul]
      exact (((isClosed_Ge L).isCompact.mul nr_cl.isCompact).image h.pc).isClosed
    · rintro _ ⟨_, o, rfl⟩
      obtain ⟨g, hg, d, hd, rfl⟩ := (Subgroup.normal_mul _ _).le o
      refine ⟨φ g⁻¹, le ⟨_, inv_mem hg, rfl⟩, ?_⟩
      rw [← map_mul, inv_mul_cancel_left, ← map_inv, ← map_mul, ← map_mul]
      exact map_mem_closure h.pc (nr_cyc cv v hd m) (by
        rintro _ ⟨k, rfl⟩
        exact ⟨k, (map_zpow φ _ k).symm⟩)
  let C : Set (ValuationSubring L) := ∅
  have cv1 := cv
  let r : ProPGrothendieck.Ge L →* (ProPGrothendieck.Ge L').map j := (Subgroup.inclusion le).comp (hmH φ)
  have rc : Continuous r := (h.pc.comp continuous_subtype_val).subtype_mk _
  have hn : ∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1 := fun s hs => by
    suffices r s = 1 from congrArg Subtype.val this
    by_contra hne
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := r s)) (Ne.symm hne)
    obtain ⟨n, he⟩ := hP U.toSubgroup U.isOpen inferInstance
    refine hU (Subgroup.mem_sInf.1 hs (U.toSubgroup.comap r) ⟨inferInstance, U.isOpen.preimage rc, exists_eq_pow_of_dvd_prime_pow (e := n) Fact.out ?_,
      fun V v _ u m => ?_⟩) rfl
    · rw [Subgroup.index_comap, ← he]; exact Subgroup.relIndex_dvd_index_of_normal _ _
    · have : r u = 1 := Subtype.ext (ine V v u m)
      rw [Subgroup.mem_comap, this]; exact one_mem _
  refine ⟨⟨C, cv1, hn⟩, ?_⟩
  have q := qt_hmH_of_trivial_on_Nu p C φ h.pc hn
  obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt L q
  obtain ⟨-, ⟨s, hs⟩, -⟩ := curveProP_openSubgroups_holds p _ K1 Ω L C _ cv1 q
  have ic : Continuous (Subgroup.inclusion le) := continuous_subtype_val.subtype_mk _
  refine (elementaryQuotient_main t.odd hP hB (φ.range.subgroupOf _) (((ProPGrothendieck.Ge L).map φ).subgroupOf _) (s.image (Subgroup.inclusion le))
    (h.po.preimage continuous_subtype_val) (fun x ⟨u, _, m⟩ => ⟨u, m⟩) ?_ ?_).imp (fun b u hu => ?_) id
  · rintro d ⟨u, hu⟩ y ⟨x, hx, m⟩
    refine ⟨u * x * u⁻¹, normal_geometricGroup.conj_mem x hx u, ?_⟩
    rw [map_mul, map_mul, map_inv, hu, m]; rfl
  · apply SetLike.coe_injective
    rw [Finset.coe_image, ← MonoidHom.map_closure, Subgroup.topologicalClosure_coe, Subgroup.coe_map,
      ic.isClosedMap.closure_image_eq_of_continuous ic, ← Subgroup.topologicalClosure_coe, hs, ← Subgroup.inclusion_range le,
      MonoidHom.coe_range, Subgroup.coe_top, Set.image_univ]
  · have : r ⟨u, hu⟩ ∈ (⊥ : Subgroup _) := b ▸ ⟨u, hu, rfl⟩
    exact congrArg Subtype.val (Subgroup.mem_bot.1 this)
theorem exists_descent_of_geometric_image_trivial₂ (vh : nrH e φ j) (cv : ProPGrothendieck.Cv L ∅) (h1 : ∀ s ∈ ProPGrothendieck.Ge L, φ s = 1) :
    ∃ (e1 : algebraicClosure K Ω' →ₐ[K] algebraicClosure K1 Ω)
    (φ1 : (algebraicClosure K1 Ω ≃ₐ[K1] algebraicClosure K1 Ω) →* E), nrH e1 φ1 j ∧ (∀ x, (e1 x : Ω) = e x) ∧
    ∀ s σ, (∀ c : algebraicClosure K1 Ω, s (c : Ω) = (σ c : Ω)) → φ1 σ = φ s := by
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have := cv.2.2.2.1
  have := isGalois_curveField_algClosure L
  have rs := restrictToConstants_surjective₂ L cv.2.2.1
  obtain ⟨φ1, c1, c2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift (restrictToConstants L) φ (continuous_restrictToConstants₂ L) rs vh.pc fun s hs => h1 s ((hm_mem s).2 fun x hx =>
    (congrArg Subtype.val (DFunLike.congr_fun hs ⟨x, mem_algebraicClosure_iff.2 hx⟩) :))
  have c3 : ∀ (s : Ω ≃ₐ[L] Ω) σ, (∀ c : algebraicClosure K1 Ω, s (c : Ω) = (σ c : Ω)) → φ1 σ = φ s := fun s σ h => by
    rw [← c2, show restrictToConstants L s = σ from AlgEquiv.ext fun c => Subtype.ext (h c)]
  let e1 : algebraicClosure K Ω' →ₐ[K] algebraicClosure K1 Ω := ⟨e.toRingHom.codRestrict _ fun x =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := K) x).algHom e).tower_top K1),
    fun c => Subtype.ext (e.commutes c)⟩
  refine ⟨e1, φ1, ⟨c1, ?_, fun σ t h x y hy => ?_⟩, fun _ => rfl, c3⟩
  · convert vh.po using 1
    ext x
    refine ⟨fun ⟨σ, h⟩ => ?_, fun ⟨s, h⟩ => ⟨_, (c2 s).trans h⟩⟩
    obtain ⟨s, rfl⟩ := rs σ
    exact ⟨s, (c2 s).symm.trans h⟩
  · obtain ⟨s, rfl⟩ := rs σ
    exact Subtype.ext (vh.cmp s t ((c2 s).symm.trans h) x y hy)
theorem isAlgebraic_of_geometric_image_trivial₃ (gs : SubPadicGaloisFieldClass) (vt : nrT p C' j) (cv : ProPGrothendieck.Cv L ∅) (h1 : ∀ s ∈ ProPGrothendieck.Ge L, φ s = 1) : ∀ f, FieldHomInducesGroupHom e φ j f → ∀ z, IsAlgebraic K1 (f z) := by
  intro f ⟨θ, a1, a2, a3⟩ z
  by_contra hz
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have : CharZero (algebraicClosure K Ω') := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω') := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K1 Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K1 Ω) := IsAlgClosure.isAlgClosed K1
  have hy : Transcendental K1 (θ z) := fun h => hz (by
    rw [a2] at h; exact (isAlgebraic_algHom_iff L.val L.val.toRingHom.injective).1 h)
  have hz' : Transcendental K (z : Ω') := fun h => hy ((h.algHom θ).tower_top K1)
  let ι : algebraicClosure K Ω' →+* algebraicClosure K1 Ω := e.toRingHom.codRestrict _ fun x =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := K) x).algHom e).tower_top K1)
  let U := adjoin (algebraicClosure K1 Ω) (Set.range θ)
  let J : Ω' →+* U := θ.toRingHom.codRestrict U fun x => subset_adjoin _ _ ⟨x, rfl⟩
  have cx : ProPGrothendieck.Cx ι J := by
    refine constantExtensionLinearDisjoint_holds₂ _ _ ι Ω' U J z (fun c => Subtype.ext (a1 c)) ?_ ?_ fun h => hy ?_
    · apply map_injective U.val
      rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, ← Set.range_comp]; rfl
    · exact isAlgebraic_subfield_of_transcendental_mem vt.cv z hz' (algebraicClosure K Ω')⟮(z : Ω')⟯.toSubfield
        (fun c => (algebraicClosure K Ω')⟮(z : Ω')⟯.algebraMap_mem (algebraMap K _ c)) (mem_adjoin_simple_self _ _)
    · exact (h.algHom U.val).restrictScalars K1
  have key : ∀ t : ProPGrothendieck.Ge L', ∃ σ : Ω ≃+* Ω, (∀ x, σ (θ x) = θ (t.1 x)) ∧ ∀ c : algebraicClosure K1 Ω, σ c = c := fun t => by
    obtain ⟨τ, ⟨b1, b2⟩, -⟩ := constantExtension_map _ _ ι Ω' U J cx ι Ω' U J cx rfl (t.1 : Ω' →+* Ω') (RingEquiv.refl _) (RingEquiv.refl _)
      (fun c => (hm_mem t.1).1 t.2 c (mem_algebraicClosure_iff.1 c.2)) fun _ => rfl
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_comp_eq_of_isAlgebraic_fieldRange U.val.toRingHom (U.val.toRingHom.comp τ)
      (isAlgebraic_subfield_of_transcendental_mem cv _ hy _ (fun c => ⟨algebraMap (algebraicClosure K1 Ω) U (algebraMap K1 _ c), rfl⟩) ⟨J z, rfl⟩)
      (isAlgebraic_subfield_of_transcendental_mem cv _ hy _ (fun c => ⟨algebraMap (algebraicClosure K1 Ω) U (algebraMap K1 _ c), congrArg Subtype.val (b2 _)⟩)
        ⟨J z, (congrArg Subtype.val (b1 z)).trans (congrArg θ (t.1.commutes z))⟩)
    exact ⟨σ, fun x => (hσ (J x)).trans (congrArg Subtype.val (b1 x)),
      fun c => (hσ (algebraMap _ U c)).trans (congrArg Subtype.val (b2 c))⟩
  choose σ s1 s2 using key
  let S : Subfield Ω := ⨅ t, RingHom.eqLocusField (σ t : Ω →+* Ω) (RingHom.id Ω)
  have := isAlgebraic_subfield_of_transcendental_mem cv _ hy S (fun c => Subfield.mem_iInf.2 fun t => s2 t (algebraMap K1 _ c))
    (Subfield.mem_iInf.2 fun t => (s1 t z).trans (congrArg θ (t.1.commutes z)))
  obtain ⟨B, hB⟩ := cv.1
  have rt : ∀ t x, σ t x ∈ (minpoly S x).rootSet Ω := fun t x => by
    let g : Ω →ₐ[S] Ω := ⟨σ t, fun c => Subfield.mem_iInf.1 c.2 t⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), ?_⟩
    change Polynomial.aeval (g x) _ = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have lf : ∀ d : (ProPGrothendieck.Ge L').map j, ∃ t : ProPGrothendieck.Ge L', j t = d := fun d => let ⟨t, a, b⟩ := d.2; ⟨⟨t, a⟩, b⟩
  choose r hr using lf
  have := (geometric_image_proP_and_infinite gs vt).2.2.2.2
  obtain ⟨d, d', ne, h⟩ := Finite.exists_ne_map_eq_of_infinite
    fun d : (ProPGrothendieck.Ge L').map j => fun x : B => (⟨σ (r d) x, rt _ _⟩ : (minpoly S (x : Ω)).rootSet Ω)
  have hL : ∀ x ∈ L, σ (r d) x = σ (r d') x := fun x hx => by
    rw [← hB] at hx
    induction hx using adjoin_induction with
    | mem x hx => exact congrArg Subtype.val (congrFun h ⟨x, hx⟩)
    | algebraMap c => exact (s2 _ (algebraMap K1 _ c)).trans (s2 _ (algebraMap K1 _ c)).symm
    | add x y _ _ a b => rw [map_add, map_add, a, b]
    | mul x y _ _ a b => rw [map_mul, map_mul, a, b]
    | inv x _ a => rw [map_inv₀, map_inv₀, a]
  let s : Ω ≃ₐ[L] Ω := AlgEquiv.ofRingEquiv (f := (σ (r d)).trans (σ (r d')).symm) fun x =>
    (RingEquiv.symm_apply_eq _).2 (hL x x.2)
  have hs : s ∈ ProPGrothendieck.Ge L := (hm_mem s).2 fun x hx => (RingEquiv.symm_apply_eq _).2
    ((s2 _ ⟨x, mem_algebraicClosure_iff.2 hx⟩).trans (s2 _ ⟨x, mem_algebraicClosure_iff.2 hx⟩).symm)
  have h4 := a3 s ((r d').1⁻¹ * (r d).1) fun x => (RingEquiv.eq_symm_apply _).2 (by
    rw [s1, ← AlgEquiv.mul_apply, mul_inv_cancel_left]; exact (s1 _ x).symm)
  rw [h1 s hs, map_mul, map_inv, inv_mul_eq_one, hr, hr] at h4
  exact ne (Subtype.ext h4.symm)
end
theorem nr_zero (gs : SubPadicGaloisFieldClass) {K L Ω Ω' E : Type} [Field K] [Field L] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra L Ω]
    [Algebra K Ω'] [Group E] [TopologicalSpace E] {L' : IntermediateField K Ω'}
    {e : algebraicClosure K Ω' →ₐ[K] Ω} {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E}
    {p : ℕ} [Fact p.Prime] [CharZero K] [IsAlgClosed Ω'] [IsTopologicalGroup E] [T2Space E] [Algebra.IsAlgebraic K Ω]
    {C' : Set (ValuationSubring L')} (t : nrT p C' j) (h : nrH e φ j) : False := by
  have := t.cv.2.2.2.1
  have := compactSpace_Ge L'
  have := (geometric_image_proP_and_infinite gs t).2.2.2.2
  have : IsAlgClosed (algebraicClosure K Ω') := IsAlgClosure.isAlgClosed K
  have : CompactSpace ((ProPGrothendieck.Ge L').map j) := (j.subgroupMap_surjective (ProPGrothendieck.Ge L')).compactSpace ((t.jc.comp continuous_subtype_val).subtype_mk _)
  have he : Function.Surjective e := by
    let _ : Algebra (algebraicClosure K Ω') Ω := e.toRingHom.toAlgebra
    have : IsScalarTower K (algebraicClosure K Ω') Ω := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
    have : Algebra.IsAlgebraic (algebraicClosure K Ω') Ω := Algebra.IsAlgebraic.tower_top (K := K) _
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  have : DiscreteTopology ((ProPGrothendieck.Ge L').map j) := by
    refine discreteTopology_of_isOpen_singleton_one ?_
    convert h.po.preimage (continuous_subtype_val (p := (· ∈ (ProPGrothendieck.Ge L').map j))) using 1
    ext ⟨_, u, hu, rfl⟩
    refine ⟨fun a => ⟨1, (map_one φ).trans (congrArg Subtype.val a).symm⟩, fun ⟨s, a⟩ => Subtype.ext ?_⟩
    have : s = 1 := AlgEquiv.ext fun y => by
      obtain ⟨x, rfl⟩ := he y
      exact (h.cmp s u a x x ((hm_mem u).1 hu _ (mem_algebraicClosure_iff.1 x.2)).symm).symm
    exact a.symm.trans (this ▸ map_one φ)
  have : Finite ((ProPGrothendieck.Ge L').map j) := finite_of_compact_of_discrete
  exact not_finite ((ProPGrothendieck.Ge L').map j)
theorem nr_ind (gs : SubPadicGaloisFieldClass) (nug : NN) {p : ℕ} [Fact p.Prime] {K Ω' E : Type} [Field K] [CharZero K]
    [Field Ω'] [IsAlgClosed Ω'] [Algebra K Ω'] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {L' : IntermediateField K Ω'} {C' : Set (ValuationSubring L')} {j : (Ω' ≃ₐ[L'] Ω') →* E} (t : nrT p C' j) (n : ℕ) :
    ∀ (L Ω : Type) [Field L] [Field Ω] [IsAlgClosed Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
      [Algebra.IsAlgebraic L Ω] (e : algebraicClosure K Ω' →ₐ[K] Ω) (φ : (Ω ≃ₐ[L] Ω) →* E),
      (⊤ : IntermediateField K L).FG → Algebra.trdeg K L = n → nrH e φ j → ∃! f, FieldHomInducesGroupHom e φ j f := by
  induction n with
  | zero =>
    intro L Ω _ _ _ _ _ _ _ _ e φ _ hn h
    have : Algebra.IsAlgebraic K L := trdeg_eq_zero_iff.1 (by simpa using hn)
    have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
    exact (nr_zero gs t h).elim
  | succ n ih =>
    intro L Ω _ _ _ _ _ _ _ _ e φ fg hn h
    obtain ⟨K1, f1, t1, t2, hb⟩ := finitelyGeneratedFieldIsCurve_holds K L n fg hn
    have f2 : (⊤ : IntermediateField K K1).FG := fg_top_iff.2 (essFiniteType_iff.2 f1)
    let M := (IsScalarTower.toAlgHom K1 L Ω).fieldRange
    let w : L ≃ₐ[K1] M := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K1 L Ω)
    have al : Algebra.IsAlgebraic M Ω := ⟨fun x =>
      ((Algebra.IsAlgebraic.isAlgebraic (R := L) x).isIntegral.map_of_comp_eq (w : L →+* M) (RingHom.id Ω) rfl).isAlgebraic⟩
    have hb' : algebraicClosure K1 M = ⊥ := by
      rw [← algebraicClosure.map_eq_of_algEquiv w, hb, IntermediateField.map_bot]
    have cv : ProPGrothendieck.Cv M ∅ := by
      refine ⟨?_, w.trdeg_eq ▸ t2, hb', al, Set.finite_empty⟩
      have : Algebra.EssFiniteType K L := fg_top_iff.1 fg
      have : Algebra.EssFiniteType K1 L := Algebra.EssFiniteType.of_comp K K1 L
      exact essFiniteType_iff.1 (Algebra.EssFiniteType.of_surjective w.toAlgHom w.surjective)
    obtain ⟨φ', h', hq⟩ := nr_tr (w.restrictScalars K) (fun _ => rfl) h
    refine hq ?_
    obtain ⟨⟨C, c1, c2⟩, h0 | h0⟩ := geometric_image_trivial_or_isOpen₂ gs t h' cv
    · obtain ⟨e1, φ1, h1, he, hφ⟩ := exists_descent_of_geometric_image_trivial₂ h' cv h0
      have := t.cv.2.2.2.1
      have : IsAlgClosed (algebraicClosure K1 Ω) := IsAlgClosure.isAlgClosed K1
      exact existsUnique_fieldMap_of_base_extension hb' he hφ (isAlgebraic_of_geometric_image_trivial₃ gs t cv h0) (ih K1 _ e1 φ1 f2 t1 h1)
    · exact existsUnique_fieldMap_of_isOpen gs nug t h' ((gs p K K1 t.gs).2 f2) c1 c2 h0

end ProPGrothendieck.HyperbolicCurves
