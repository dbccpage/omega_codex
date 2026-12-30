import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Homomorphisms.FieldEmbedding

noncomputable section
namespace ProPGrothendieck
open IntermediateField
section
variable {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group E] [TopologicalSpace E] {L L' : IntermediateField K Ω}

theorem exists_open_subgroup_fixing_finset_image [Algebra.IsAlgebraic L Ω] {A : Type} (e : A → Ω) (B : Finset A) :
    ∃ U : Subgroup (Ω ≃ₐ[L] Ω), IsOpen (U : Set (Ω ≃ₐ[L] Ω)) ∧ ∀ s ∈ U, ∀ z ∈ B, s (e z) = e z := by
  refine ⟨⨅ z : B, MulAction.stabilizer _ (e z), ?_, fun s hs z hz => Subgroup.mem_iInf.1 hs ⟨z, hz⟩⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun z => stabilizer_isOpen_of_isIntegral _

def hmH (ψ : (Ω ≃ₐ[L] Ω) →* E) : Ge L →* (Ge L).map ψ := ψ.subgroupMap (Ge L)

theorem qt_hmH_of_trivial_on_Nu (p : ℕ) (C) (ψ : (Ω ≃ₐ[L] Ω) →* E) (hψ : Continuous ψ) (hn : ∀ s ∈ MaxProPUnramifiedKernel L C p, ψ s.1 = 1) : IsStableUnramifiedProPQuotient L C p (hmH ψ) := by
  refine ⟨(hψ.comp continuous_subtype_val).subtype_mk _, ψ.subgroupMap_surjective _, fun s hs => Subtype.ext (hn s hs), ⟨?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩ g
  refine ⟨⟨g * x * g⁻¹, normal_geometricGroup.conj_mem _ x.2 g⟩, Subtype.ext ?_, rfl⟩
  have : ψ x = 1 := congrArg Subtype.val hx
  change ψ (g * x * g⁻¹) = 1
  simp [this]

variable [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
  {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω ≃ₐ[L'] Ω) →* E}

theorem isFieldOfKernel_of_represents_tower {T e} (h : Rep L (hmH φ) T e) : hmR φ _ T e := by
  refine ⟨fun x => (h.1 x).trans ⟨fun a s hs h1 => a ⟨s, hs⟩ (Subtype.ext h1), fun a s hs => a s s.2 (congrArg Subtype.val hs)⟩,
    fun s hs d hd z => ?_, fun d => d.2⟩
  have : d = hmH φ ⟨s, hs⟩ := Subtype.ext hd.symm
  rw [this]; exact h.2 _ z

theorem tower_stable_of_small_constants_lift [IsTopologicalGroup E] [T2Space E] [Algebra.IsAlgebraic L Ω] [IsGalois L' Ω] (p : ℕ) [Fact p.Prime]
    {T T' : BranchedGaloisCover (algebraicClosure K Ω) ((Ge L).map φ)}
    {e : T.KK →ₐ[algebraicClosure K Ω] Ω} {e' : T'.KK →ₐ[algebraicClosure K Ω] Ω}
    (R : hmR φ _ T e) (R' : hmR j _ T' e') (hφ : Continuous φ) (hj : Continuous j) (hs : Function.Surjective j)
    (hc : ∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → s x = t x)
    (hU : ∀ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∃ c : Finset (algebraicClosure K Ω),
      ∀ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω, (∀ x ∈ c, σ x = x) →
        ∃ s ∈ U, ∀ x : algebraicClosure K Ω, s (x : Ω) = (σ x : Ω)) : T.SmallAutomorphismsLiftToTowers p T' K (Tr p) := by
  intro B B'
  obtain ⟨U, hU1, hU2⟩ := exists_open_subgroup_fixing_finset_image (L := L) e B
  obtain ⟨U', hU1', hU2'⟩ := exists_open_subgroup_fixing_finset_image (L := L') e' B'
  have ho : IsOpenMap j := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (hj.isClosedMap.isQuotientMap hj hs)).isOpenMap
  obtain ⟨c, hc'⟩ := hU ⟨U ⊓ (U'.map j).comap φ, hU1.inter ((ho _ hU1').preimage hφ)⟩
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨s, ⟨h1, t, h2, h3⟩, h4⟩ := hc' σ hσ
  obtain ⟨τ, hτ⟩ := R.tau s
  obtain ⟨τ', hτ'⟩ := R'.tau t
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_map_geometricGroup φ s
  refine ⟨τ, τ', κ, ⟨fun x => tower_aut_algebraMap_const_eq hτ _ _ (h4 x), fun d => R.conj hτ d _ (hκ d), fun z hz => e.toRingHom.injective ?_⟩,
    ⟨fun x => tower_aut_algebraMap_const_eq hτ' _ _ ?_, fun d => R'.conj hτ' d _ (by rw [hκ, h3]), fun z hz => e'.toRingHom.injective ?_⟩, trivial⟩
  · exact (hτ z).trans (hU2 s h1 z hz)
  · rw [← hc s t h3.symm _ (mem_algebraicClosure_iff.1 x.2), h4]
  · exact (hτ' z).trans (hU2' t h2 z hz)
end

theorem proPHomConjectureForCurves_of_tower_statements (F : InF) (H : ConstantDescentStatements) (hp : CurvesBelowTowersStatements.CompleteQuotientIsProP) (hl : RestrictionToConstantsOpenSurjective) (ho : GaloisActsOnTower) (hc : allCurveTowerCofinalLevels) (hq : allQuotientTowerExists) (hr : allOpenSubgroupTowerLevels) (ht : allUniqueTowerMorphism) : ProPHomConjectureForCurves := by
  intro p _ K Ω E _ _ _ _ _ L L' C C' _ _ _ _ φ j p2 sp cv cv' jc js jk ab φc φo φn cmp
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨_, -, -, -, hU⟩ := hl K Ω L C cv
  obtain ⟨_, -⟩ := hl K Ω L' C' cv'
  have jn : ∀ s : Ge L', j s.1 = 1 ↔ s ∈ MaxProPUnramifiedKernel L' C' p := fun s => by
    rw [← MonoidHom.mem_ker, jk]
    exact Subgroup.mem_map_iff_mem (Ge L').subtype_injective
  have q := qt_hmH_of_trivial_on_Nu p C φ φc φn
  have q' := qt_hmH_of_trivial_on_Nu p C' j jc fun s hs => (jn s).2 hs
  obtain ⟨_, _, -⟩ := (hp p K Ω L C cv).2 _ _ q
  obtain ⟨_, _, -⟩ := (hp p K Ω L' C' cv').2 _ _ q'
  obtain ⟨⟨T, e, r⟩, -⟩ := hc p _ K Ω L C _ cv q
  obtain ⟨⟨T0, e0, r0⟩, c0⟩ := hc p _ K Ω L' C' _ cv' q'
  have cof0 : Cof p T0 := by
    refine c0 p2 (H.emb p _ K sp).1 (Subgroup.ext fun s => ?_) ?_ T0 e0 r0
    · rw [← jn, MonoidHom.mem_ker, Subtype.ext_iff]; rfl
    · obtain ⟨x, hx, y, hy, h⟩ := ab
      refine ⟨hmH j ⟨x, hx⟩, hmH j ⟨y, hy⟩, fun h' => h ?_⟩
      rw [map_mul, map_mul]; exact congrArg Subtype.val h'
  have R := isFieldOfKernel_of_represents_tower r
  have R0 := isFieldOfKernel_of_represents_tower r0
  have le : (Ge L).map φ ≤ (Ge L').map j := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := js (φ s)
    exact ⟨t, (hm_mem t).2 fun x hx => (cmp s t ht.symm x hx).symm.trans ((hm_mem s).1 hs x hx), ht⟩
  let V : Subgroup ((Ge L').map j) := ((Ge L).map φ).subgroupOf _
  have Vo : IsOpen (V : Set ((Ge L').map j)) := by
    convert φo.preimage (continuous_subtype_val (p := (· ∈ (Ge L').map j))) using 1
    ext ⟨_, t, ht, rfl⟩
    refine ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, (hm_mem s).2 fun x hx => ?_, h⟩⟩
    exact (cmp s t h x hx).trans ((hm_mem t).1 ht x hx)
  let b : V ≃* (Ge L).map φ := Subgroup.subgroupOfEquivOfLe le
  have bc : Continuous b.toMonoidHom := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  obtain ⟨T', i, qu⟩ := hq _ _ _ T0 V b.toMonoidHom Vo bc b.surjective
  have cof := hr p _ _ _ T0 V _ T' i Vo bc b.bijective qu cof0
  have is : Function.Surjective i := fun y => (qu.2 y).2 fun v hv => by
    have : v = 1 := b.injective (hv.trans (map_one b).symm)
    simp [this]
  have R' : hmR j _ T' (e0.comp i) := by
    refine ⟨fun x => ?_, fun s hs d hd z => ?_, fun d => le d.2⟩
    · rw [← R0.rng, AlgHom.coe_comp, is.range_comp]
    · obtain ⟨v, rfl⟩ := b.surjective d
      exact (congrArg e0 (qu.1 v z)).trans (R0.act s hs v hd _)
  have := cv'.2.2.2.1
  refine exists_field_embedding_inducing_hom cv.2.1 cv'.2.1 R R' js cmp (fun u hu h => ?_) (ht p _ _ K sp T T' cof (tower_stable_of_small_constants_lift p R R' φc jc js cmp hU))
  have : hmH j ⟨u, hu⟩ = 1 := T0.inj <| RingEquiv.ext fun z => e0.toRingHom.injective <| by
    obtain ⟨y, rfl⟩ := is z
    rw [map_one]
    exact (R0.act u hu _ rfl _).trans (h y)
  exact congrArg Subtype.val this
end ProPGrothendieck
