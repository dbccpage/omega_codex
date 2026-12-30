import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.CentraliserNearOne

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter Classical IntermediateField Topology AbsoluteGrothendieck
section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem act_uniq (hU : allEquivariantEmbeddingUnique) {p : ℕ} [Fact p.Prime] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)} (hs : IsOddProPSurfaceGroup p a b) (hi : Nonempty (k →+* PadicAlgCl p)) (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g)
    {σ : k → k} {κ : MulAut Q} {τ τ' : RingAut T.KK} (h : T.LiesOverWithActionFixing σ τ κ ∅) (h' : T.LiesOverWithActionFixing σ τ' κ ∅) : τ = τ' := by
  let θ : T.KK →ₐ[k] T.KK := { (τ.trans τ'.symm).toRingHom with commutes' := fun c => τ'.symm_apply_eq.2 ((h.1 c).trans (h'.1 c).symm) }
  have := hU p k Q a b Q hs hi T T ⊤ (Subgroup.subtype ⊤) θ (AlgHom.id _ _) hT isOpen_univ (by simp) fun v z =>
    ⟨τ'.symm_apply_eq.2 (by
      show τ (T.af v z) = τ' (T.af v (τ'.symm (τ z)))
      rw [h.2.1, h'.2.1, τ'.apply_symm_apply]), rfl⟩
  exact RingEquiv.ext fun z => τ'.symm_apply_eq.1 (DFunLike.congr_fun this z)
theorem act_lev (hK : allTowerSecondProperty) (T : BranchedGaloisCover k Q) (M : OpenNormalSubgroup Q) (z : fx k T.af M.toSubgroup) : ∃ s : Finset k, ∀ σ : k ≃+* k, (∀ x ∈ s, σ x = x) →
    ∃ θ, IsSemilinearLevelMap T M.toSubgroup σ id θ ∧ θ z = z := by
  obtain ⟨n, hn⟩ := ((ga_holds₂ k Q T).2.1 M.toSubgroup M.isOpen).1
  obtain ⟨u, hu, v, hv, -, -, e⟩ := (hK k Q T.KK T.af M.toOpenSubgroup n T.lin hn).2.2.2.2.2.2
  have st : ∀ q, ∀ y ∈ fx k T.af M.toSubgroup, T.af q y ∈ fx k T.af M.toSubgroup := fun q y hy => (tower_mem_fixedField_iff T _ _).2 fun d hd => by
    have := (tower_mem_fixedField_iff T _ _).1 hy _ (M.isNormal'.conj_mem' d hd q)
    rw [← RingAut.mul_apply, ← map_mul, show d * q = q * (q⁻¹ * d * q) by group, map_mul, RingAut.mul_apply, this]
  let S0 : Set T.KK := ⋃ w ∈ ({u, v, z.1} : Set T.KK), Set.range fun d => T.af d w
  have h0 : S0.Finite := (Set.toFinite _).biUnion fun w _ => (finiteOrbitsTranscendenceOne_holds k Q T.KK T.af T.lin).1 w
  have h1 : ∀ w ∈ ({u, v, z.1} : Set T.KK), w ∈ S0 := fun w hw => Set.mem_biUnion hw ⟨1, by simp⟩
  have h2 : ∀ q, ∀ y ∈ S0, T.af q y ∈ S0 := fun q y hy => by
    obtain ⟨w, hw, d, rfl⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_biUnion hw ⟨q * d, by simp⟩
  let S : Set (fx k T.af M.toSubgroup) := Subtype.val ⁻¹' S0
  have hS : adjoin k S = ⊤ := by
    refine top_unique fun y _ => ?_
    have : fx k T.af M.toSubgroup ≤ lift (adjoin k S) := by
      refine e.ge.trans (adjoin_le_iff.2 ?_)
      rw [lift_adjoin]
      rintro w (rfl | rfl)
      · exact subset_adjoin _ _ ⟨⟨w, hu⟩, h1 _ (by simp), rfl⟩
      · exact subset_adjoin _ _ ⟨⟨w, hv⟩, h1 _ (by simp), rfl⟩
    exact (mem_lift y).1 (this y.2)
  obtain ⟨s, hs⟩ := act_lift S (h0.preimage Subtype.val_injective.injOn) hS
  refine ⟨s, fun σ hσ => ?_⟩
  obtain ⟨θ, h3, h4⟩ := hs σ hσ
  refine ⟨θ, ⟨h3, fun q y y' hy => ?_⟩, h4 z (h1 _ (by simp))⟩
  let A : fx k T.af M.toSubgroup →+* fx k T.af M.toSubgroup :=
    ((T.af q : T.KK →+* T.KK).comp (fx k T.af M.toSubgroup).val.toRingHom).codRestrict _ fun y => st q _ y.2
  have hA : ∀ c, A (algebraMap k _ c) = algebraMap k _ c := fun c => Subtype.ext (T.lin.1 q c)
  have := act_ind hS (((θ : _ →+* _).comp A).eqLocusField (A.comp θ)) (fun c => by
    show θ (A _) = A (θ _)
    rw [hA, h3, hA]) (fun w hw => by
    show θ (A w) = A (θ w)
    rw [h4 w hw, h4 _ (h2 q _ hw)]) y
  rw [show y' = A y from Subtype.ext hy]
  exact congrArg Subtype.val this
end
theorem act_of : allEquivariantEmbeddingUnique → allTowerSecondProperty → allTowerFirstProperty → allTowerAction := by
  intro hU hK hO p _ k _ _ _ Q _ _ _ _ _ _ g a b F E _ _ _ _ _ _ _ _ j π κ hs _ hi hjc hji hπc _ hker hκ T hT h
  choose φ hφ using h
  have hm : ∀ e e', φ (e * e') = φ e * φ e' := fun e e' => act_uniq hU hs hi T hT (hφ _)
    ⟨fun c => by rw [RingAut.mul_apply, (hφ e').1, (hφ e).1, map_mul]; rfl,
     fun d z => by rw [RingAut.mul_apply, (hφ e').2.1, (hφ e).2.1, map_mul]; rfl, by simp⟩
  let Φ : E →* RingAut T.KK := MonoidHom.mk' φ hm
  refine ⟨Φ, hφ, fun q => act_uniq hU hs hi T hT (hφ _) ⟨fun c => ?_, fun d z => ?_, by simp⟩, fun z => ?_⟩
  · have : π (j q) = 1 := (hker ▸ ⟨q, rfl⟩ : j q ∈ π.ker)
    rw [this, T.lin.1]; rfl
  · have : κ (j q) d = q * d * q⁻¹ := hji (by simp [hκ])
    rw [this, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]
  let N : OpenSubgroup Q := ⟨(MulAction.stabilizer (RingAut T.KK) z).comap T.af, T.lin.2 z⟩
  have hN : z ∈ fx k T.af N := (tower_mem_fixedField_iff T _ _).2 fun d hd => hd
  obtain ⟨N', hN'⟩ := hO p k Q a b hs hi T hT N
  obtain ⟨M, hM⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one (N ⊓ N').isClopen (N ⊓ N').one_mem
  have hz : z ∈ fx k T.af M.toSubgroup := (tower_mem_fixedField_iff T _ _).2 fun d hd => (hM hd).1
  obtain ⟨s, hs⟩ := act_lev hK T M ⟨z, hz⟩
  have h1 : ∀ᶠ e in 𝓝 (1 : E), ∀ x ∈ s, π e x = x := (eventually_all_finset s).2 fun x _ =>
    ((stabilizer_isOpen_of_isIntegral (K := F) x).preimage hπc).mem_nhds (by simp)
  refine Subgroup.isOpen_of_mem_nhds ((MulAction.stabilizer (RingAut T.KK) z).comap Φ) (g := 1) ?_
  filter_upwards [h1, act_cen j κ hjc hji hκ M.toSubgroup M.isOpen] with e he hc
  obtain ⟨θ, hθ, hθz⟩ := hs (π e).toRingEquiv he
  have h2 : ∀ d, κ e d ∈ M.toSubgroup ↔ d ∈ M.toSubgroup := fun d =>
    ⟨fun h => by simpa using M.toSubgroup.mul_mem h (hc d), fun h => by simpa using M.toSubgroup.mul_mem h (M.toSubgroup.inv_mem (hc d))⟩
  obtain ⟨t, ht⟩ := exists_ringAut_restrict_of_range_stable (fx k T.af M.toSubgroup).val.toRingHom (φ e) fun w => by
    have : ∀ w, w ∈ Set.range (fx k T.af M.toSubgroup).val.toRingHom ↔ w ∈ fx k T.af M.toSubgroup := fun w => ⟨fun ⟨y, h⟩ => h ▸ y.2, fun h => ⟨⟨w, h⟩, rfl⟩⟩
    rw [this, this, tower_mem_fixedField_iff, tower_mem_fixedField_iff]
    refine ⟨fun h d hd => (φ e).injective (by rw [(hφ e).2.1, h _ ((h2 d).2 hd)]), fun h d hd => ?_⟩
    obtain ⟨d, rfl⟩ := (κ e).surjective d
    rw [← (hφ e).2.1, h _ ((h2 d).1 hd)]
  replace ht : ∀ y, (t y).1 = φ e y.1 := ht
  have h3 := hN' M (fun d hd => (hM hd).2) (θ.trans t.symm) ⟨fun c => t.symm_apply_eq.2 (Subtype.ext (by
      rw [ht]; exact (congrArg Subtype.val (hθ.1 c)).trans ((hφ e).1 c).symm)), fun q y y' hy => (φ e).injective (by
      have e1 := (tower_mem_fixedField_iff T _ _).1 (θ y).2 _ (hc q)
      show φ e (t.symm (θ y')).1 = φ e (T.af q (t.symm (θ y)).1)
      rw [(hφ e).2.1, ← ht, ← ht, t.apply_symm_apply, t.apply_symm_apply, hθ.2 q y y' hy]
      conv_rhs => rw [← e1, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
      rfl)⟩ ⟨z, hz⟩ hN
  have h4 : t ⟨z, hz⟩ = ⟨z, hz⟩ := (hθz.symm.trans (t.symm_apply_eq.1 h3)).symm
  exact (ht _).symm.trans (congrArg Subtype.val h4)
end ProPGrothendieck.SurfaceActionLimitTower.C
