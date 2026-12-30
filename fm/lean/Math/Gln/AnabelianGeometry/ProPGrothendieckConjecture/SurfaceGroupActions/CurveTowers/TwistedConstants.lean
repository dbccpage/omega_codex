import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Main

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {k Q G F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra F k] [Algebra.IsAlgebraic F k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)}
theorem existsUnique_equivariant_algHom (hS : IsOddProPSurfaceGroup p a b) (hι : Nonempty (k →+* Qb p)) (sp : IsSubPadic p F) (T : BranchedGaloisCover k Q) (T' : BranchedGaloisCover k G) (hT : T.IsFreeOnPlacesWithGenus g) (r : G →* Q) (rc : Continuous r) (ro : IsOpen (r.range : Set Q))
    (st : ∀ B B', ∃ c : Finset k, ∀ s : k ≃ₐ[F] k, (∀ x ∈ c, s x = x) → ∃ τ τ' κ κ', T.LiesOverWithActionFixing s τ κ B ∧ T'.LiesOverWithActionFixing s τ' κ' B' ∧ ∀ v, r (κ' v) = κ (r v)) :
    ∃! θ : T.KK →ₐ[k] T'.KK, ∀ v z, θ (T.af (r v) z) = T'.af v (θ z) := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun θ θ' h h' => allEquivariantEmbeddingUnique_holds inQ p k Q a b G hS hι T T' ⊤ (r.comp (Subgroup.subtype ⊤)) θ θ' hT isOpen_univ
    (by rwa [MonoidHom.range_comp, Subgroup.range_subtype, ← MonoidHom.range_eq_map]) fun v z => ⟨h _ z, h' _ z⟩
  have : CompactSpace r.range := isCompact_iff_compactSpace.1 (r.range.isClosed_of_isOpen ro).isCompact
  obtain ⟨h, a', b', T1, e, -, hS', h1, hE⟩ := exists_fullTower_restrict_openSubgroup inF hS T hT r.range ro
  let q : (⊤ : Subgroup G) →* r.range := r.rangeRestrict.comp (Subgroup.subtype ⊤)
  have qs : Function.Surjective q := fun ⟨_, v, rfl⟩ => ⟨⟨v, trivial⟩, rfl⟩
  obtain ⟨T2, i, hi⟩ := allQuotientTowerExists_holds k r.range G T' ⊤ q isOpen_univ ((rc.comp continuous_subtype_val).subtype_mk _) qs
  obtain ⟨ψ, hψ⟩ := cm_TH inQ inH p k r.range a' b' F hS' sp T2 T1 h1 fun B B' => by
    obtain ⟨c, hc⟩ := st (B'.image e) (B.image i)
    refine ⟨c, fun s hs => ?_⟩
    obtain ⟨τ, τ', κ, κ', o, o', w⟩ := hc s hs
    let κV : (⊤ : Subgroup G) →* (⊤ : Subgroup G) := ((κ' : G →* G).comp (Subgroup.subtype ⊤)).codRestrict ⊤ fun _ => trivial
    have sj : Function.Surjective κV := fun v => ⟨⟨κ'.symm v, trivial⟩, Subtype.ext (κ'.apply_symm_apply _)⟩
    have kk : ∀ v, κV v ∈ q.ker ↔ v ∈ q.ker := fun v => by
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff, Subtype.ext_iff]
      show r (κ' v) = 1 ↔ r v = 1
      rw [w, MulEquiv.map_eq_one_iff]
    obtain ⟨μ, hμ⟩ := exists_mulAut_descend_of_ker_iff q qs κV sj kk
    obtain ⟨τ2, o2⟩ := exists_ov_on_quotient_tower qs hi o' κV (fun _ => rfl) sj kk hμ B fun z hz => Finset.mem_image_of_mem _ hz
    let τ1 : RingAut T1.KK := (e.toRingEquiv.trans τ).trans e.toRingEquiv.symm
    have t : ∀ z, e (τ1 z) = τ (e z) := fun z => e.apply_symm_apply _
    refine ⟨τ2, τ1, μ, o2, ⟨fun c => e.injective ?_, fun d z => e.injective ?_, fun z hz => e.injective ?_⟩, trivial⟩
    · rw [t, e.commutes, e.commutes, o.1]
    · obtain ⟨v, rfl⟩ := qs d
      rw [t, hμ, hE, hE, t, o.2.1]
      exact congrArg (fun d => T.af d _) (w v).symm
    · rw [t, o.2.2 _ (Finset.mem_image_of_mem _ hz)]
  refine ⟨(i.comp ψ).comp e.symm.toAlgHom, fun v z => ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective z
  show i (ψ (e.symm (T.af (q ⟨v, trivial⟩) (e z)))) = T'.af v (i (ψ (e.symm (e z))))
  rw [← hE, e.symm_apply_apply, e.symm_apply_apply, hψ, hi.1]
theorem exists_tower_twisted_constants (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g) (σ : k ≃+* k) : ∃ (U : BranchedGaloisCover k Q) (J : T.KK ≃+* U.KK), U.IsFreeOnPlacesWithGenus g ∧ (∀ c, J (algebraMap k _ c) = algebraMap k _ (σ c)) ∧ ∀ d z, J (T.af d z) = U.af d (J z) := by
  obtain ⟨U, J, h⟩ := inF.bcx k k Q σ T
  refine ⟨U, RingEquiv.ofBijective J ⟨J.injective, fun y => ?_⟩, ((inF.gluing₂ k k Q σ T T U U J J h h).2.2.2.2 g).1 hT, h.cst, h.eqv⟩
  have : adjoin k (Set.range J) ≤ J.fieldRange.toIntermediateField fun c => ⟨algebraMap k _ (σ.symm c), (h.cst _).trans (congrArg _ (σ.apply_symm_apply c))⟩ :=
    adjoin_le_iff.2 fun _ h => h
  exact this (h.gen ▸ mem_top)
theorem existsUnique_equivariant_tower_hom (hS : IsOddProPSurfaceGroup p a b) (hι : Nonempty (k →+* Qb p)) (sp : IsSubPadic p F) (T : BranchedGaloisCover k Q) (T' : BranchedGaloisCover k G) (hT : T.IsFreeOnPlacesWithGenus g) (r : G →* Q) (rc : Continuous r) (ro : IsOpen (r.range : Set Q)) (σ : k ≃ₐ[F] k)
    (st : ∀ B B', ∃ c : Finset k, ∀ s : k ≃ₐ[F] k, (∀ x ∈ c, s x = x) → ∃ τ τ' κ κ', T.LiesOverWithActionFixing (σ⁻¹ * s * σ : k ≃ₐ[F] k) τ κ B ∧ T'.LiesOverWithActionFixing s τ' κ' B' ∧ ∀ v, r (κ' v) = κ (r v)) :
    ∃! θ : T.KK →+* T'.KK, (∀ c, θ (algebraMap k _ c) = algebraMap k _ (σ c)) ∧ ∀ v z, θ (T.af (r v) z) = T'.af v (θ z) := by
  classical
  obtain ⟨U, J, hU, j1, j2⟩ := exists_tower_twisted_constants T hT σ.toRingEquiv
  replace j1 : ∀ c, J (algebraMap k _ c) = algebraMap k _ (σ c) := j1
  obtain ⟨θ, h1, h2⟩ := existsUnique_equivariant_algHom hS hι sp U T' hU r rc ro fun B B' => by
    obtain ⟨c, hc⟩ := st (B.image J.symm) B'
    refine ⟨c, fun s hs => ?_⟩
    obtain ⟨τ, τ', κ, κ', o, o', w⟩ := hc s hs
    let τ1 : RingAut U.KK := (J.symm.trans τ).trans J
    have t : ∀ z, τ1 (J z) = J (τ z) := fun z => congrArg (fun y => J (τ y)) (J.symm_apply_apply z)
    refine ⟨τ1, τ', κ, κ', ⟨fun c => ?_, fun d z => ?_, fun z hz => ?_⟩, o', w⟩
    · obtain ⟨c, rfl⟩ := σ.surjective c
      rw [← j1, t, o.1, j1]
      exact congrArg _ (σ.apply_symm_apply _)
    · obtain ⟨z, rfl⟩ := J.surjective z
      rw [← j2, t, t, o.2.1, j2]
    · exact (congrArg J (o.2.2 _ (Finset.mem_image_of_mem _ hz))).trans (J.apply_symm_apply z)
  refine ⟨(θ : U.KK →+* T'.KK).comp J, ⟨fun c => (congrArg θ (j1 c)).trans (θ.commutes _), fun v z => (congrArg θ (j2 _ z)).trans (h1 v _)⟩, fun η ⟨e1, e2⟩ => ?_⟩
  let ψ : U.KK →ₐ[k] T'.KK := ⟨η.comp J.symm, fun c => by
    obtain ⟨c, rfl⟩ := σ.surjective c
    show η (J.symm _) = _
    rw [← j1, J.symm_apply_apply, e1]⟩
  have t : ∀ z, ψ (J z) = η z := fun z => congrArg η (J.symm_apply_apply z)
  rw [← h2 ψ fun v z => by
    obtain ⟨z, rfl⟩ := J.surjective z
    rw [← j2, t, t, e2]]
  exact RingHom.ext fun z => (t z).symm
end
theorem hm_holds : MapsBetweenLevels := by
  intro p _ k Q _ _ _ _ _ _ _ _ _ _ hk F E _ _ _ _ _ _ _ _ j π κ sp ⟨jc, ji, pc, po, _, hκ⟩ J l l' T T' e kj _ ko le on on'
  have kc : ∀ e, Continuous (κ e) := fun e => by
    rw [(jc.isClosedEmbedding ji).isInducing.continuous_iff]
    simp only [Function.comp_def, hκ]
    fun_prop
  have km : ∀ a b x, κ a (κ b x) = κ (a * b) x := fun a b x => by rw [map_mul]; rfl
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have : CompactSpace l'.O.toSubgroup := isCompact_iff_compactSpace.1 l'.O.isClosed.isCompact
  have : CompactSpace π.range := isCompact_iff_compactSpace.1 (isCompact_range pc)
  have om : IsOpenMap π := po.isOpenMap_subtype_val.comp (π.rangeRestrict.isOpenMap_of_sigmaCompact π.rangeRestrict_surjective (pc.subtype_mk _))
  let φ : l'.O.toSubgroup →* l.O.toSubgroup := ((κ e⁻¹ : Q →* Q).comp l'.O.toSubgroup.subtype).codRestrict _ fun v => le (ko _ _ v.2)
  have fc : Continuous φ := ((kc _).comp continuous_subtype_val).subtype_mk _
  let r : l'.Y.Q →* l.Y.Q := l'.q.liftOfSurjective l'.sur ⟨l.q.comp φ, fun v hv => show φ v ∈ l.q.ker from
    l.ker ▸ klA φ fc (fun x hx => kj _ _ hx) (l'.ker ▸ hv)⟩
  have hr : ∀ v, r (l'.q v) = l.q (φ v) := fun v => l'.q.liftOfRightInverse_comp_apply _ _ _ v
  have fe : ∀ (u : l.O.toSubgroup) (v : l'.O.toSubgroup), v.1 = κ e u → φ v = u := fun u v h => Subtype.ext (show κ e⁻¹ v.1 = u by rw [h, km]; simp)
  have rc : Continuous r := (l'.con.isClosedMap.isQuotientMap l'.con l'.sur).continuous_iff.2 (by rw [show r ∘ l'.q = l.q ∘ φ from funext hr]; exact l.con.comp fc)
  have ro : IsOpen (r.range : Set l.Y.Q) := Subgroup.isOpen_mono (H₁ := (l'.O.toSubgroup.subgroupOf _).map l.q)
    (fun _ ⟨u, hu, h⟩ => ⟨l'.q ⟨κ e u, ko _ _ hu⟩, by rw [hr, fe u _ rfl, h]⟩) (l.q.isOpenMap_of_sigmaCompact l.sur l.con _ (l'.O.isOpen.preimage continuous_subtype_val))
  refine (existsUnique_congr fun θ => and_congr_right fun _ => ⟨fun h u v w z => ?_, fun h v z => ?_⟩).1
    (existsUnique_equivariant_tower_hom (a := tp l.Y.a) (b := tp l.Y.b) ⟨l.Y.odd, fun N hN _ => l.Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup l.Y.sf⟩ hk sp T T' on.1 r rc ro (π e) fun B B' => ?_)
  · rw [← h, hr, fe u v w]
  · obtain ⟨v, rfl⟩ := l'.sur v
    rw [hr]
    exact h _ v (show v.1 = κ e (κ e⁻¹ v.1) by rw [km]; simp) z
  obtain ⟨U, hU⟩ := on.2 B
  obtain ⟨U', hU'⟩ := on'.2 B'
  obtain ⟨c, hc⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 ((om _ ((U.isOpen.preimage (f := fun x => e⁻¹ * x * e) (by fun_prop)).inter U'.isOpen)).mem_nhds
    ⟨1, ⟨show e⁻¹ * 1 * e ∈ U by simp [one_mem], one_mem U'⟩, map_one π⟩)
  refine ⟨c, fun s hs => ?_⟩
  obtain ⟨d, ⟨d1, d2⟩, rfl⟩ := hc s hs
  obtain ⟨τ, μ, o, w⟩ := hU _ d1
  obtain ⟨τ', μ', o', w'⟩ := hU' _ d2
  refine ⟨τ, τ', μ, μ', by rwa [← map_inv, ← map_mul, ← map_mul], o', fun v => ?_⟩
  obtain ⟨v, rfl⟩ := l'.sur v
  rw [← w' v ⟨κ d v, ko _ _ v.2⟩ rfl, hr, hr]
  exact w _ _ (show κ e⁻¹ (κ d v.1) = κ (e⁻¹ * d * e) (κ e⁻¹ v.1) by rw [km, km, mul_inv_cancel_right])
end ProPGrothendieck.TowerLevels₃
