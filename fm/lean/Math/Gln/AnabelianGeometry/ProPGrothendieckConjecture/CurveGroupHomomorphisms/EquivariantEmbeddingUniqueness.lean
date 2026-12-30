import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.FaithfulCompactAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.UnramifiedOutside
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ConjugationCosetSums
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.HeisenbergMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

theorem exists_algHom_lift_of_forall_mem_range {k A B C : Type} [Field k] [Field A] [Field B] [Field C] [Algebra k A] [Algebra k B] [Algebra k C]
    (i : B →ₐ[k] C) (θ : A →ₐ[k] C) (h : ∀ z, θ z ∈ Set.range i) : ∃ ψ : A →ₐ[k] B, ∀ z, i (ψ z) = θ z := by
  choose f hf using h
  have hi : Function.Injective i := i.toRingHom.injective
  refine ⟨{ toFun := f, map_one' := hi ?_, map_mul' := fun x y => hi ?_, map_zero' := hi ?_,
            map_add' := fun x y => hi ?_, commutes' := fun c => hi ?_ }, hf⟩
  · rw [hf, map_one, map_one]
  · rw [map_mul, hf, hf, hf, map_mul]
  · rw [hf, map_zero, map_zero]
  · rw [map_add, hf, hf, hf, map_add]
  · rw [hf, AlgHom.commutes, AlgHom.commutes]

variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)}

omit [CharZero k] [IsAlgClosed k] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q] in
theorem fx_comp_subtype_top {KK : Type} [Field KK] [Algebra k KK] (af : Q →* RingAut KK) (D : Subgroup Q) :
    fx k (af.comp D.subtype) ⊤ = fx k af D := by
  unfold fx
  congr 1
  ext z
  exact ⟨fun h d hd => h ⟨d, hd⟩ trivial, fun h d _ => h d.1 d.2⟩

theorem genus_fixedField_openSubgroup_fullTower (F : InF) (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g) (D : Subgroup Q) (hD : IsOpen (D : Set Q)) (h : ℕ)
    (he : h + D.index = 1 + D.index * g) : IsFunctionFieldOfGenus k (fx k T.af D) h := by
  have hfx := (F.ga k Q T).1
  let j : fx k T.af ⊤ →ₐ[k] T.KK := (fx k T.af ⊤).val
  have hj : ProfiniteSurfaceGroupLocal.Fix T.af j := fun z =>
    ⟨fun h => ⟨⟨z, (hfx ⊤ z).2 fun d _ => h d⟩, rfl⟩, by
      rintro ⟨m, rfl⟩ f
      exact (hfx ⊤ _).1 m.2 f trivial⟩
  obtain ⟨⟨i1, i2, i3, e0⟩, hfr⟩ := hT
  obtain ⟨M', _, _, _, _, _, j', i, S', hj', -, hS', hRH⟩ :=
    ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.riemannHurwitzOpenSubgroup_of_place_orbits ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ Q T.KK T.af j D ⊥ ∅ T.lin hj hD inferInstance bot_le
      (fun f hf => T.inj (hf.trans (map_one _).symm)) (fun O _ _ _ f hf => hfr O f hf)
  have h0 : S' = ∅ := Finset.eq_empty_of_forall_notMem fun W hW => by
    obtain ⟨_, h1, -⟩ := (hS' W).1 hW
    exact Finset.notMem_empty _ h1
  have hr : j'.fieldRange = fx k T.af D := by
    ext z
    rw [hfx, AlgHom.mem_fieldRange, ← hj' z]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d d.2⟩
  let E : M' ≃ₐ[k] fx k T.af D := (AlgEquiv.ofInjectiveField j').trans (equivOfEq hr)
  refine ((F.gn k M' _ _ ⟨_, inferInstance, inferInstance, rfl⟩).1 (RingEquiv.refl k) E.toRingEquiv
    (fun c => E.commutes c) h).2 ?_
  rw [h0, e0] at hRH
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hRH
  have he' : (h : ℤ) + D.index = 1 + D.index * g := by exact_mod_cast he
  have : (h : ℤ) = FunctionFieldAdelesRiemannRoch.gen k M' := by linarith
  exact_mod_cast this

theorem exists_fullTower_restrict_openSubgroup (F : InF) (hS : IsOddProPSurfaceGroup p a b) (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g) (D : Subgroup Q) (hD : IsOpen (D : Set Q)) :
    ∃ (h : ℕ) (a' b' : Fin h → (⊤ : Subgroup D)) (T' : BranchedGaloisCover k D) (e : T'.KK ≃ₐ[k] T.KK),
      h + D.index = 1 + D.index * g ∧ IsOddProPSurfaceGroup p a' b' ∧ T'.IsFreeOnPlacesWithGenus h ∧ ∀ (d : D) z, e (T'.af d z) = T.af d (e z) := by
  obtain ⟨h, a1, b1, h1, he⟩ := ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p hS.2.1 a b hS.2.2 D hD
  have hG : IsFunctionFieldOfGenus k (fx k (T.af.comp D.subtype) ⊤) h := by
    rw [fx_comp_subtype_top]
    exact genus_fixedField_openSubgroup_fullTower F T hT D hD h he
  have hf : ∀ (O : Place k T.KK) (d : D), ProfiniteSurfaceGroupLocal.MapsPlaceTo (T.af.comp D.subtype) d O O → d = 1 :=
    fun O d hd => Subtype.ext (hT.2 O d.1 hd)
  let T' : BranchedGaloisCover k D :=
    { KK := T.KK
      af := T.af.comp D.subtype
      lin := ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩
      inj := T.inj.comp Subtype.val_injective
      curveCondition := ⟨h, hG⟩
      ram := ⟨∅, fun O d hd hO => absurd (hf O d hO) hd⟩ }
  exact ⟨h, _, _, T', AlgEquiv.refl, he, ⟨hS.1, GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hS.2.1 hD, GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p D a1 b1 h1⟩,
    ⟨hG, hf⟩, fun _ _ => rfl⟩

theorem towerMorphism_eq_id_of_fullTower (F : InF) (Z : PadicConstantsStatements) (hS : IsOddProPSurfaceGroup p a b) (hι : Nonempty (k →+* Qb p)) (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g)
    (φ : T.KK →ₐ[k] T.KK) (hφ : T.Mor T φ) : φ = AlgHom.id k T.KK := by
  obtain ⟨ι⟩ := hι
  obtain ⟨U, J, hE⟩ := F.bcx k (Qb p) Q ι T
  obtain ⟨g1, -, -, -, g5⟩ := F.gluing₂ k (Qb p) Q ι T T U U J J hE hE
  have hU := (g5 g).1 hT
  obtain ⟨τ, ⟨hτ, hc⟩, -⟩ := g1 φ.toRingHom (RingEquiv.refl _) (RingEquiv.refl _) (fun c => φ.commutes c) fun _ => rfl
  let Φ : U.KK →ₐ[Qb p] U.KK := { τ with commutes' := hc }
  have hΦ : U.Mor U Φ := fun d z => by
    have hu := g1 ((T.af d).toRingHom.comp φ.toRingHom) (RingEquiv.refl _) (RingEquiv.refl _)
      (fun c => (congrArg (T.af d) (φ.commutes c)).trans (T.lin.1 d c)) fun _ => rfl
    have e := hu.unique (y₁ := τ.comp (U.af d).toRingHom) (y₂ := (U.af d).toRingHom.comp τ)
      ⟨fun w => (congrArg τ (hE.eqv d w).symm).trans ((hτ _).trans (congrArg J (hφ d w))),
        fun c => (congrArg τ (U.lin.1 d c)).trans (hc c)⟩
      ⟨fun w => (congrArg (U.af d) (hτ w)).trans (hE.eqv d _).symm,
        fun c => (congrArg (U.af d) (hc c)).trans (U.lin.1 d c)⟩
    exact RingHom.congr_fun e z
  have hI : U.Mor U (AlgHom.id _ _) := fun _ _ => rfl
  have hSt := (Z.auxiliary_statement_holds₄ p Q a b hS U _ ⟨U, _, hU, hI, rfl⟩).1
  have e := (Z.iso p Q a b hS U U hU hU hSt).unique hΦ hI
  refine AlgHom.ext fun z => J.injective ?_
  exact (hτ z).symm.trans (AlgHom.congr_fun e (J z))

theorem towerMorphism_unique_of_fullTower (F : InF) (Z : PadicConstantsStatements) (hS : IsOddProPSurfaceGroup p a b) (hι : Nonempty (k →+* Qb p)) (T1 T : BranchedGaloisCover k Q) (hT : T1.IsFreeOnPlacesWithGenus g)
    (θ θ' : T1.KK →ₐ[k] T.KK) (h : T1.Mor T θ) (h' : T1.Mor T θ') : θ = θ' := by
  have e := Z.unq p k Q a b hS hι T _ _ ⟨T1, θ, hT, h, rfl⟩ ⟨T1, θ', hT, h', rfl⟩
  obtain ⟨φ, hφ⟩ := exists_algHom_lift_of_forall_mem_range θ' θ fun z => by
    have : θ z ∈ θ'.fieldRange := e ▸ ⟨z, rfl⟩
    exact this
  have h1 := towerMorphism_eq_id_of_fullTower F Z hS hι T1 hT φ fun d z => θ'.toRingHom.injective (by
    show θ' _ = θ' _
    rw [hφ, h' d, hφ, h d])
  refine AlgHom.ext fun z => ?_
  rw [← hφ, h1]
  rfl

omit [TotallyDisconnectedSpace Q] in
theorem continuous_of_equivariant_tower_embedding {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (T1 : BranchedGaloisCover k Q) (T : BranchedGaloisCover k G) (V : Subgroup G)
    (r : V →* Q) (θ : T1.KK →ₐ[k] T.KK) (h : ∀ v z, θ (T1.af (r v) z) = T.af v (θ z)) : Continuous r :=
  continuous_of_isLocallyConstant_action T1.inj T1.lin.2 r fun z => by
    refine IsLocallyConstant.desc _ θ ?_ θ.toRingHom.injective
    have e : (θ ∘ fun v : V => T1.af (r v) z) = (fun f : G => T.af f (θ z)) ∘ Subtype.val := funext fun v => h v z
    rw [e]
    exact (isLocallyConstant_orbit_map₂ T.lin.2 (θ z)).comp_continuous continuous_subtype_val

theorem allEquivariantEmbeddingUnique_of_quotientTowerExists (F : InF) (Z : PadicConstantsStatements) (hq : allQuotientTowerExists) : allEquivariantEmbeddingUnique := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b G _ _ _ _ _ _ hS hι T1 T V r θ θ' hT hV hD he
  have hc := continuous_of_equivariant_tower_embedding T1 T V r θ fun v z => (he v z).1
  have : CompactSpace r.range := isCompact_iff_compactSpace.1 (r.range.isClosed_of_isOpen hD).isCompact
  obtain ⟨h, a', b', T', e, -, hS', hT', hE⟩ := exists_fullTower_restrict_openSubgroup F hS T1 hT r.range hD
  obtain ⟨T2, i, hi, hr⟩ := hq k r.range G T V r.rangeRestrict hV (hc.subtype_mk _) r.rangeRestrict_surjective
  have key : ∀ η : T1.KK →ₐ[k] T.KK, (∀ v z, η (T1.af (r v) z) = T.af v (η z)) →
      ∃ ψ : T'.KK →ₐ[k] T2.KK, T'.Mor T2 ψ ∧ ∀ z, i (ψ z) = η (e z) := fun η hη => by
    obtain ⟨ψ, hψ⟩ := exists_algHom_lift_of_forall_mem_range i (η.comp e.toAlgHom) fun z => (hr _).2 fun v hv => by
      have h1 : r v = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hv)
      have h2 := hη v (e z)
      rw [h1, map_one] at h2
      exact h2.symm
    have hψ' : ∀ z, i (ψ z) = η (e z) := hψ
    refine ⟨ψ, fun d z => i.toRingHom.injective ?_, hψ'⟩
    obtain ⟨v, rfl⟩ := r.rangeRestrict_surjective d
    show i _ = i _
    rw [hi, hψ', hψ', hE]
    exact hη v _
  obtain ⟨ψ, h1, h2⟩ := key θ fun v z => (he v z).1
  obtain ⟨ψ', h1', h2'⟩ := key θ' fun v z => (he v z).2
  have h3 := towerMorphism_unique_of_fullTower F Z hS' hι T' T2 hT' ψ ψ' h1 h1'
  refine AlgHom.ext fun z => ?_
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [← h2, ← h2', h3]

end ProPGrothendieck
