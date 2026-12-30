import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ConstantExtensionMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck
open IntermediateField

theorem curveSource_core {K K1 Ω Ω' E : Type} [Field K] [Field K1] [Field Ω] [Field Ω'] [Algebra K K1] [Algebra K1 Ω] [Algebra K Ω]
    [IsScalarTower K K1 Ω] [Algebra K Ω'] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] {L : IntermediateField K1 Ω} {L' : IntermediateField K Ω'}
    [CharZero (algebraicClosure K Ω')] [IsAlgClosed (algebraicClosure K Ω')]
    [CharZero (algebraicClosure K1 Ω)] [IsAlgClosed (algebraicClosure K1 Ω)]
    {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E} [CompactSpace ((Ge L).map φ)] [TotallyDisconnectedSpace ((Ge L).map φ)]
    {T U : BranchedGaloisCover (algebraicClosure K1 Ω) ((Ge L).map φ)} {T' : BranchedGaloisCover (algebraicClosure K Ω') ((Ge L).map φ)}
    {e : T.KK →ₐ[algebraicClosure K1 Ω] Ω} {e' : T'.KK →ₐ[algebraicClosure K Ω'] Ω'}
    {ι : algebraicClosure K Ω' →+* algebraicClosure K1 Ω} {J : T'.KK →+* U.KK}
    [IsAlgClosed Ω] [IsAlgClosed Ω'] [IsGalois L Ω] [Algebra.IsAlgebraic L' Ω'] [Nontrivial ((Ge L).map φ)]
    (ε : algebraicClosure K Ω' →ₐ[K] Ω) (hε : ∀ x, (ι x : Ω) = ε x) (hL' : Algebra.trdeg K L' = 1)
    (R : hmR φ _ T e) (R' : hmR j _ T' e') (hE : T'.Ext ι U J) (hj : Function.Surjective j)
    (hc : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (ι y : Ω) = s (ι x))
    (hf : ∀ u ∈ Ge L', (∀ z, u (e' z) = e' z) → j u = 1) (hT : ∃! θ, U.Mor T θ) : ∃! f, FieldHomInducesGroupHom ε φ j f := by
  obtain ⟨θ0, h0, hu⟩ := hT
  obtain ⟨w, hw⟩ := exists_ringHom_factor_of_mem_range e'.toRingHom (algebraMap L' Ω') R'.base
  have hw' : ∀ z, e' (w z) = z := hw
  obtain ⟨θ, hθ⟩ := exists_ringHom_extension_of_isAlgebraic e'.toRingHom ((e.comp θ0).toRingHom.comp J) (isAlgebraic_subfield_of_trdeg_eq_one hL' hL' (AlgHom.id K L') _ fun z => ⟨w z, hw z⟩)
  have hθ' : ∀ z, θ (e' z) = e (θ0 (J z)) := hθ
  obtain ⟨f0, hf0⟩ := exists_ringHom_factor_of_mem_range (algebraMap L Ω) (θ.comp (algebraMap L' Ω')) fun z => by
    have : θ z ∈ (⊥ : IntermediateField L Ω) := by
      rw [InfiniteGalois.mem_bot_iff_fixed]
      intro s
      obtain ⟨t, ht⟩ := hj (φ s)
      rw [← hw', hθ']
      exact (equivariant_of_unique_mor R R' hE hc h0 hu ht.symm (w z) (w z) (by rw [hw']; exact (t.commutes z).symm)).symm
    exact mem_bot.1 this
  have hf0' : ∀ z : L', (f0 z : Ω) = θ z := hf0
  have h1 : ∀ x : algebraicClosure K Ω', θ x = ε x := fun x => by
    have := hθ' (algebraMap _ _ x)
    rw [hE.cst, θ0.commutes, e.commutes, e'.commutes] at this
    exact this.trans (hε x)
  have h2 : ∀ c, θ (algebraMap K Ω' c) = algebraMap K Ω c := fun c => (h1 (algebraMap K _ c)).trans (ε.commutes c)
  let f : L' →ₐ[K] L := { toRingHom := f0, commutes' := fun c => Subtype.ext ((hf0' _).trans (h2 c)) }
  refine ⟨f, ⟨{ toRingHom := θ, commutes' := h2 }, h1, fun z => (hf0' z).symm, fun s t h => ?_⟩, ?_⟩
  · obtain ⟨t', ht'⟩ := hj (φ s)
    have ha : ∀ z, (t⁻¹ * t') (e' z) = e' z := fun z => by
      obtain ⟨z', hz'⟩ := R'.keep t' z
      have h5 : θ (t' (e' z)) = θ (t (e' z)) := by
        rw [← hz', hθ', equivariant_of_unique_mor R R' hE hc h0 hu ht'.symm z z' hz', ← hθ']; exact (h _).symm
      rw [AlgEquiv.mul_apply, θ.injective h5, ← AlgEquiv.mul_apply]; simp
    have := hf _ ((hm_mem _).2 fun x hx => by
      have := ha (algebraMap (algebraicClosure K Ω') _ ⟨x, mem_algebraicClosure_iff.2 hx⟩)
      rwa [e'.commutes] at this) ha
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    rw [this, ht']
  · rintro f' ⟨θ', a1, a2, a3⟩
    obtain ⟨θ1, m1, m2⟩ := exists_tower_mor_constant_extension R R' hE f' θ'.toRingHom (fun x => (a1 x).trans (hε x).symm) a2 a3
    ext z
    change (f' z : Ω) = f0 z
    rw [hf0', ← hw', hθ', ← hu θ1 m1, m2, hw']
    exact (a2 z).symm

theorem homConjectureOpenCase_of_towers (hc : allCurveTowerCofinalLevels) (hx : allConstantFieldChange) (ht : allUniqueTowerMorphism) : HomConjectureOpenCase := by
  intro p _ K K1 Ω Ω' E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L L' C' A ε φ j vt vh _ sp1 ⟨C, cv, φn⟩ Vo
  have : CharZero K1 := charZero_of_injective_algebraMap (algebraMap K K1).injective
  have : CharZero (algebraicClosure K Ω') := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω') := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K1 Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K1 Ω) := IsAlgClosure.isAlgClosed K1
  have cv' := vt.cv
  have js := vt.js
  obtain ⟨_, -, -, -, hU⟩ := restrictionToConstantsOpenSurjective_holds K1 Ω L C cv
  obtain ⟨_, -⟩ := restrictionToConstantsOpenSurjective_holds K Ω' L' C' cv'
  have jn : ∀ s : Ge L', j s.1 = 1 ↔ s ∈ MaxProPUnramifiedKernel L' C' p := fun s => by
    rw [← MonoidHom.mem_ker, vt.jk]
    exact Subgroup.mem_map_iff_mem (Ge L').subtype_injective
  have q := qt_hmH_of_trivial_on_Nu p C φ vh.pc φn
  have q' := qt_hmH_of_trivial_on_Nu p C' j vt.jc fun s hs => (jn s).2 hs
  obtain ⟨_, _, -⟩ := (prp_holds p K1 Ω L C cv).2 _ _ q
  obtain ⟨_, _, -⟩ := (prp_holds p K Ω' L' C' cv').2 _ _ q'
  obtain ⟨⟨T, e, r⟩, -⟩ := hc p _ K1 Ω L C _ cv q
  obtain ⟨⟨T0, e0, r0⟩, c0⟩ := hc p _ K Ω' L' C' _ cv' q'
  have cof0 : Cof p T0 := by
    refine c0 vt.odd (emb p _ K vt.sp).1 (Subgroup.ext fun s => ?_) ?_ T0 e0 r0
    · rw [← jn, MonoidHom.mem_ker, Subtype.ext_iff]; rfl
    · obtain ⟨x, hx, y, hy, h⟩ := vt.nab
      refine ⟨hmH j ⟨x, hx⟩, hmH j ⟨y, hy⟩, fun h' => h ?_⟩
      rw [map_mul, map_mul]; exact congrArg Subtype.val h'
  have R := isFieldOfKernel_of_represents_tower r
  have R0 := isFieldOfKernel_of_represents_tower r0
  have εa : ∀ x, IsAlgebraic K1 (ε x) := fun x => ((Algebra.IsAlgebraic.isAlgebraic (R := K) x).algHom ε).tower_top K1
  let ι : algebraicClosure K Ω' →+* algebraicClosure K1 Ω :=
    ε.toRingHom.codRestrict (algebraicClosure K1 Ω) fun x => mem_algebraicClosure_iff.2 (εa x)
  have le : (Ge L).map φ ≤ (Ge L').map j := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := js (φ s)
    refine ⟨t, (hm_mem t).2 fun x hx => ?_, ht⟩
    have := vh.cmp s t ht.symm ⟨x, mem_algebraicClosure_iff.2 hx⟩ ⟨t x, mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply₂ t hx)⟩ rfl
    rw [(hm_mem s).1 hs _ (εa _)] at this
    exact congrArg Subtype.val (ε.toRingHom.injective this)
  let V : Subgroup ((Ge L').map j) := ((Ge L).map φ).subgroupOf _
  let b : V ≃* (Ge L).map φ := Subgroup.subgroupOfEquivOfLe le
  have : Nontrivial ((Ge L).map φ) := by
    by_contra hn
    have := not_nontrivial_iff_subsingleton.1 hn
    have : Finite V := Finite.of_equiv _ b.symm.toEquiv
    have := V.quotient_finite_of_isOpen Vo
    have := vt.inf
    exact not_finite_iff_infinite.2 vt.inf (Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := V)).symm)
  have bc : Continuous b.toMonoidHom := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  obtain ⟨T', i, qu⟩ := allQuotientTowerExists_holds _ _ _ T0 V b.toMonoidHom Vo bc b.surjective
  have cof := allOpenSubgroupTowerLevels_holds p _ _ _ T0 V _ T' i Vo bc b.bijective qu cof0
  have is : Function.Surjective i := fun y => (qu.2 y).2 fun v hv => by
    have : v = 1 := b.injective (hv.trans (map_one b).symm)
    simp [this]
  have R' : hmR j _ T' (e0.comp i) := by
    refine ⟨fun x => ?_, fun s hs d hd z => ?_, fun d => le d.2⟩
    · rw [← R0.rng, AlgHom.coe_comp, is.range_comp]
    · obtain ⟨v, rfl⟩ := b.surjective d
      exact (congrArg e0 (qu.1 v z)).trans (R0.act s hs v hd _)
  obtain ⟨U, J, hE⟩ := bcx_holds _ _ _ ι T'
  refine curveSource_core ε (fun _ => rfl) cv'.2.1 R R' hE js vh.cmp (fun u hu h => ?_)
    (ht p _ _ K1 sp1 T U (hx p _ _ _ ι T' U J hE cof) (st_of_lifts_near_one p R R' hE vh.cmp vh.pc vt.jc js hU))
  have : hmH j ⟨u, hu⟩ = 1 := T0.inj <| RingEquiv.ext fun z => e0.toRingHom.injective <| by
    obtain ⟨y, rfl⟩ := is z
    rw [map_one]
    exact (R0.act u hu _ rfl _).trans (h y)
  exact congrArg Subtype.val this
end ProPGrothendieck
