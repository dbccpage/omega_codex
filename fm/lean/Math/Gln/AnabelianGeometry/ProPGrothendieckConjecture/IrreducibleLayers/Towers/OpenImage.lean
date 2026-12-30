import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.CompactAutomorphismGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EqualGenusRamification

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
omit [T2Space Q] in
theorem endomorphismsEquicontinuous_of_top [TotallyDisconnectedSpace Q] (h : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q)) : endomorphismsEquicontinuous Q := by
  obtain ⟨s, hs⟩ := h
  intro U hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := interior U) isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have hf : {t : Q →* Q ⧸ N.toSubgroup | IsLocallyConstant t}.Finite :=
    Set.Finite.of_finite_image (f := fun t (x : s) => t x) (Set.toFinite _) fun t ht t' ht' e => MonoidHom.ext fun x =>
      (hs.le.trans (Subgroup.topologicalClosure_minimal _ (t := t.eqLocus t') ((Subgroup.closure_le _).2 fun y hy => congrFun e ⟨y, hy⟩)
        ⟨IsLocallyConstant.prodMk ht ht' {z | z.1 ≠ z.2}⟩)) trivial
  have h1 : ∀ᶠ x in 𝓝 (1 : Q), ∀ t ∈ {t : Q →* Q ⧸ N.toSubgroup | IsLocallyConstant t}, t x = t 1 :=
    (eventually_all_finite hf).2 fun t ht => IsLocallyConstant.eventually_eq ht 1
  refine h1.mono fun x hx f hc => interior_subset (hN ?_)
  have h2 := hx ((QuotientGroup.mk' N.toSubgroup).comp f) ((ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ N.toSubgroup N.isOpen).comp_continuous hc)
  rw [map_one] at h2
  exact (QuotientGroup.eq_one_iff _).1 h2
theorem exists_compact_continuous_aut_group (he : endomorphismsEquicontinuous Q) : ∃ (A : Type) (_ : Group A) (_ : TopologicalSpace A) (_ : IsTopologicalGroup A) (_ : CompactSpace A) (_ : T2Space A) (K : A →* MulAut Q),
    Function.Injective K ∧ (Continuous fun z : A × Q => K z.1 z.2) ∧ (∀ c : MulAut Q, Continuous c → ∃ u, K u = c) ∧
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (κ : E →* MulAut Q), (Continuous fun z : E × Q => κ z.1 z.2) → ∃ k : E →* A, Continuous k ∧ ∀ e, K (k e) = κ e := by
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  have lift : ∀ c : MulAut Q, Continuous c → ∃ u, meK u = c := fun c h => ⟨unitOfContinuousMulAut c h (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := c.toEquiv) h), rfl⟩
  refine ⟨(meM Q)ˣ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, meK, injective_units_to_mulAut,
    (continuous_meF_uncurry_of_equicontinuous he).comp (f := fun z : (meM Q)ˣ × Q => (z.1.1, z.2)) (by fun_prop), lift, fun E _ _ _ κ h => ?_⟩
  choose k0 h0 using fun e => lift (κ e) (h.comp (Continuous.prodMk_right e))
  let k : E →* (meM Q)ˣ := .mk' k0 fun u v => injective_units_to_mulAut (by rw [map_mul, h0, h0, h0, map_mul])
  have c0 : Continuous fun e => (k e).1 := continuous_of_continuous_meF_apply fun x => (h.comp (f := fun e => (e, x)) (by fun_prop)).congr fun e => (DFunLike.congr_fun (h0 e) x).symm
  exact ⟨k, Units.continuous_iff.2 ⟨c0, (c0.comp continuous_inv).congr fun e => congrArg Units.val (map_inv k e)⟩, h0⟩
theorem isClosed_sUnion_marks {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (T : BranchedGaloisCover k Q) (h : ∀ q, ∀ x ∈ ⋃₀ PlaceStabilizers k T.af, q * x * q⁻¹ ∈ ⋃₀ PlaceStabilizers k T.af) : IsClosed (⋃₀ PlaceStabilizers k T.af) := by
  obtain ⟨S, hS⟩ := T.ram
  have e : ⋃₀ PlaceStabilizers k T.af = (⋃₀ PlaceStabilizers k T.af ∩ {1}) ∪ ⋃ O ∈ S, (fun z : Q × Q => z.1 * z.2 * z.1⁻¹) '' Set.univ ×ˢ {d | ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O} := by
    refine Set.Subset.antisymm (fun d m => ?_) (Set.union_subset Set.inter_subset_left (Set.iUnion₂_subset fun O _ => ?_))
    · by_cases n : d = 1
      · exact .inl ⟨m, n⟩
      obtain ⟨_, ⟨O, rfl⟩, m⟩ := m
      obtain ⟨O0, a, f, b⟩ := hS O d n m
      refine .inr (Set.mem_iUnion₂.2 ⟨O0, a, (f, f⁻¹ * d * f), ⟨trivial, fun z => ?_⟩, by group⟩)
      rw [b, m, b, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
      simp [mul_assoc]
    · rintro _ ⟨z, m, rfl⟩
      exact h _ _ ⟨_, ⟨O, rfl⟩, m.2⟩
  rw [e]
  exact ((Set.finite_singleton 1).inter_of_right _).isClosed.union (S.finite_toSet.isClosed_biUnion fun O _ =>
    ((isCompact_univ.prod (isClosed_setOf_mv _ T.lin O).isCompact).image (by fun_prop)).isClosed)
theorem exists_normalizer_preserving_marks (he : endomorphismsEquicontinuous Q) {J : Set Q} (cJ : IsClosed J) {Γ E : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Q) (π : E →* Γ) (cκ : Continuous fun z : E × Q => κ z.1 z.2) (cπ : Continuous π) (kp : IsStableUnderAction κ J) :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : CompactSpace H) (_ : T2Space H) (μ : H →* MulAut Q) (ρ : H →* Γ) (δ : E →* H),
      (Continuous fun z : H × Q => μ z.1 z.2) ∧ Continuous ρ ∧ Continuous δ ∧ (∀ e, μ (δ e) = κ e ∧ ρ (δ e) = π e) ∧ (∀ h h', μ h = μ h' → ρ h = ρ h' → h = h') ∧ IsStableUnderAction μ J ∧ δ.range.Normal ∧
      ∀ (c : MulAut Q) s, Continuous c → (∀ x, c x ∈ J ↔ x ∈ J) → (∀ e, ∃ e', κ e' = c * κ e * c⁻¹ ∧ π e' = s * π e * s⁻¹) → ∃ h, μ h = c ∧ ρ h = s := by
  obtain ⟨A, _, _, _, _, _, K, ki, kc, lift, into⟩ := exists_compact_continuous_aut_group he
  obtain ⟨k, ck, hk⟩ := into E κ cκ
  let H := conjIntoSelfSubgroup (k.prod π).range (isCompact_range (ck.prodMk cπ)).isClosed
  have hH : ∀ x, x ∈ H.toSubgroup ↔ ∀ e, ∃ e', k e' = x.1 * k e * x.1⁻¹ ∧ π e' = x.2 * π e * x.2⁻¹ := fun x =>
    ⟨fun h e => (h _ ⟨e, rfl⟩).imp fun _ r => Prod.ext_iff.1 r, by rintro h _ ⟨e, rfl⟩; exact (h e).imp fun _ r => Prod.ext r.1 r.2⟩
  have cH : IsClosed (H.toSubgroup : Set (A × Γ)) := H.isClosed'
  generalize H.toSubgroup = H at hH cH
  let S : Subgroup (A × Γ) :=
    { carrier := {x | ∀ y ∈ J, K x.1 y ∈ J ∧ K x.1⁻¹ y ∈ J}
      one_mem' := fun y m => by simpa using m
      mul_mem' := fun {a b} u v y m => by simpa using ⟨(u _ (v y m).1).1, (by simpa using (v _ (u y m).2).2)⟩
      inv_mem' := fun {a} u y m => by simpa using (u y m).symm }
  have cS : IsClosed (S : Set (A × Γ)) := by
    show IsClosed {x : A × Γ | ∀ y ∈ J, K x.1 y ∈ J ∧ K x.1⁻¹ y ∈ J}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => (cJ.preimage (kc.comp (f := fun x : A × Γ => (x.1, y)) (by fun_prop))).inter
      (cJ.preimage (kc.comp (f := fun x : A × Γ => (x.1⁻¹, y)) (by fun_prop)))
  let δ : E →* ↥(S ⊓ H) := (k.prod π).codRestrict _ fun e => ⟨fun y m => ⟨(hk e).symm ▸ kp e y m, by rw [MonoidHom.prod_apply, ← map_inv, hk]; exact kp _ y m⟩,
    (hH _).2 fun d => ⟨e * d * e⁻¹, by simp, by simp⟩⟩
  refine ⟨↥(S ⊓ H), inferInstance, inferInstance, inferInstance, isCompact_iff_compactSpace.1 (cS.inter cH).isCompact, inferInstance, K.comp ((MonoidHom.fst _ _).comp (Subgroup.subtype _)),
    (MonoidHom.snd _ _).comp (Subgroup.subtype _), δ, kc.comp (f := fun z : ↥(S ⊓ H) × Q => (z.1.1.1, z.2)) (by fun_prop), continuous_snd.comp continuous_subtype_val, (ck.prodMk cπ).subtype_mk _,
    fun e => ⟨hk e, rfl⟩, fun h h' a b => Subtype.ext (Prod.ext (ki a) b), fun h y m => (h.2.1 y m).1, ⟨?_⟩, fun c s u v w => ?_⟩
  · rintro _ ⟨e, rfl⟩ h
    exact ((hH _).1 h.2.2 e).imp fun _ r => Subtype.ext (Prod.ext r.1 r.2)
  · obtain ⟨c, rfl⟩ := lift c u
    exact ⟨⟨(c, s), fun y m => ⟨(v y).2 m, (v _).1 (by simpa using m)⟩, (hH _).2 fun e => (w e).imp fun e' r => ⟨ki (by rw [map_mul, map_mul, map_inv, hk, hk]; exact r.1), r.2⟩⟩, rfl, rfl⟩
end
theorem isOpen_map_inf_of_isOpen_map {H Γ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] (ρ : H →* Γ) (c : Continuous ρ)
    (S R : Subgroup H) (cS : IsClosed (S : Set H)) (o : IsOpen (R : Set H)) (h : IsOpen (S.map ρ : Set Γ)) : IsOpen ((S ⊓ R).map ρ : Set Γ) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 cS.isCompact
  let σ : S →* Γ := ρ.comp S.subtype
  have pc : Continuous σ := c.comp continuous_subtype_val
  have po : IsOpen (σ.range : Set Γ) := by rwa [MonoidHom.range_comp, Subgroup.range_subtype]
  have : CompactSpace σ.range := isCompact_iff_compactSpace.1 (isCompact_range pc)
  have om : IsOpenMap σ := po.isOpenMap_subtype_val.comp (σ.rangeRestrict.isOpenMap_of_sigmaCompact σ.rangeRestrict_surjective (pc.subtype_mk _))
  convert om _ (o.preimage continuous_subtype_val) using 1
  ext s
  exact ⟨fun ⟨x, m, e⟩ => ⟨⟨x, m.1⟩, m.2, e⟩, fun ⟨x, m, e⟩ => ⟨x, ⟨x.2, m⟩, e⟩⟩
end ProPGrothendieck.IR
