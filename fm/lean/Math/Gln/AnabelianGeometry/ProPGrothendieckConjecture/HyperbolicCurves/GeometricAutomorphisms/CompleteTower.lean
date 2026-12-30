import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.LinearMapsModInner
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Example

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
theorem not_trivial_action_on_full_tower {p : ℕ} [Fact p.Prime] {k Q K : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)} [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] (hs : ProPGrothendieck.IsOddProPSurfaceGroup p a b) (hK : ProPGrothendieck.IsSubPadic p K) {T : ProPGrothendieck.BranchedGaloisCover k Q} (hf : T.IsFreeOnPlacesWithGenus g) :
    ¬ T.SmallAutomorphismsLiftToTowers p T K fun _ κ => κ = 1 := fun h => by
  obtain ⟨k0, _, _, _, ι, ι0, T0, T0', U, U', J, J', I, I', -, e', -, f', hU⟩ := exists_countable_constants_descent_to_padic p a b inF inH hs hK h
  have hf0 := ((inF.gluing₂ k0 k Q ι T0' T0' T T J' J' e' e').2.2.2.2 g).2 hf
  have hfU := ((inF.gluing₂ k0 _ Q ι0 T0' T0' U' U' I' I' f' f').2.2.2.2 g).1 hf0
  obtain ⟨B, h0⟩ := (sta_holds p Q a b hs U' _ ⟨U', AlgHom.id _ _, hfU, fun _ _ => rfl, rfl⟩).2
  obtain ⟨c, hc⟩ := hU ∅ B
  obtain ⟨σ, -, hx, ne⟩ := (ine_holds₂ p).2 c
  obtain ⟨-, τ, _, -, o, rfl⟩ := hc σ hx
  exact ne (Units.ext (CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hs.2.2 (h0 σ τ 1 o).2 fun _ _ _ _ => (one_mul _).symm))
theorem x0_cof {p : ℕ} [Fact p.Prime] {k G K : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] (hK : ProPGrothendieck.IsSubPadic p K) {T : ProPGrothendieck.BranchedGaloisCover k G} (hc : ProPGrothendieck.Cof p T) :
    ¬ ∀ B, ∃ c : Finset k, ∀ σ : k ≃ₐ[K] k, (∀ x ∈ c, σ x = x) → ∃ τ, T.LiesOverWithActionFixing σ τ 1 B := fun h => by
  classical
  obtain ⟨V, -, -, -, Q, _, _, _, _, _, _, g, a, b, q, T1, i, hs, -, qs, hf, ⟨q1, q2⟩, -⟩ := hc ⊤ isOpen_univ
  refine not_trivial_action_on_full_tower hs hK hf fun B B' => ?_
  obtain ⟨c, hc⟩ := h ((B ∪ B').image i)
  refine ⟨c, fun σ o => ?_⟩
  obtain ⟨τ, h1, h2, h3⟩ := hc σ o
  obtain ⟨τ1, h6⟩ := th_res τ (i : T1.KK →+* T.KK) fun y => (q2 _).trans (.trans (forall₂_congr fun v _ => by
    rw [← show τ (T.af v y) = T.af v (τ y) from h2 v y, τ.injective.eq_iff]) (q2 y).symm)
  have h7 : ∀ z, i (τ1 z) = τ (i z) := h6
  have hi : Function.Injective i := (i : T1.KK →+* T.KK).injective
  have ov : ∀ A ⊆ B ∪ B', T1.LiesOverWithActionFixing σ τ1 1 A := fun A s => ⟨fun x => hi (by rw [h7, i.commutes, i.commutes, h1]), fun d z => hi (by
    obtain ⟨v, rfl⟩ := qs d
    rw [h7, q1, h2, MulAut.one_apply, MulAut.one_apply, q1, h7]), fun z m => hi (by rw [h7, h3 _ (Finset.mem_image_of_mem _ (s m))])⟩
  exact ⟨τ1, τ1, 1, ov _ Finset.subset_union_left, ov _ Finset.subset_union_right, rfl⟩
theorem x0_img {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] {f : G →* H} (c : Continuous f)
    {A : Subgroup G} (a : IsClosed (A : Set G)) (o : IsOpen (A.map f : Set H)) {U : Set G} (u : IsOpen U) : IsOpen (f '' (A ∩ U)) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 a.isCompact
  have c' : Continuous (f.subgroupMap A) := (c.comp continuous_subtype_val).subtype_mk _
  convert o.isOpenMap_subtype_val _ ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (c'.isClosedMap.isQuotientMap c' (f.subgroupMap_surjective A))).isOpenMap _ (u.preimage continuous_subtype_val)) using 1
  ext y
  exact ⟨fun ⟨x, m, e⟩ => ⟨_, ⟨⟨x, m.1⟩, m.2, rfl⟩, e⟩, fun ⟨_, ⟨x, m, rfl⟩, e⟩ => ⟨x, ⟨x.2, m⟩, e⟩⟩
theorem x0_holds : X0 := by
  intro p _ K Ω _ _ _ _ _ L C p2 sp cv ⟨x, y, na⟩
  have := cv.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero L
  have := Ge_normal₃ L
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  obtain ⟨E, _, _, _, _, j, jc, js, jk⟩ := mvQ (normal_map_Nu L C p) ((isClosed_Ge L).isClosedEmbedding_subtypeVal.isClosedMap _ (by
    rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1))
  have := (Ge_normal₃ L).map j js
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (Subgroup.centralizer ((ProPGrothendieck.Ge L).map j : Set E)).comap j := ⟨_, rfl⟩
  have zn : Z.Normal := hZ ▸ inferInstance
  have zc : IsClosed (Z : Set (Ω ≃ₐ[L] Ω)) := hZ ▸ (Set.isClosed_centralizer _).preimage jc
  have zm : ∀ s, s ∈ Z ↔ ∀ u ∈ ProPGrothendieck.Ge L, j u * j s = j s * j u := fun s => hZ ▸ ⟨fun h u m => h _ ⟨u, m, rfl⟩, by rintro h _ ⟨u, m, rfl⟩; exact h u m⟩
  have e : InnerActingElements p L C = ProPGrothendieck.Ge L ⊔ Z := by
    rw [InnerActingElements, ← Subgroup.closure_eq Z, ← jk]
    congr 2
    refine Set.ext fun s => .trans (forall₂_congr fun u _ => ?_) (zm s).symm
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, eq_comm]
  have cl : IsClosed ((ProPGrothendieck.Ge L ⊔ Z : Subgroup _) : Set (Ω ≃ₐ[L] Ω)) := by
    rw [Subgroup.normal_mul]
    exact zc.mul_left_of_isCompact (isClosed_Ge L).isCompact
  change _ ∧ _ ∧ _
  rw [e]
  refine ⟨inferInstance, by_contra fun o => ?_, fun g hg => ?_⟩
  · have : (ProPGrothendieck.Ge L ⊔ Z).FiniteIndex := ⟨o⟩
    obtain ⟨c, hc⟩ := exists_finset_lift_constants_mem_openSubgroup L cv.2.2.1 ⟨_, Subgroup.isOpen_of_isClosed_of_finiteIndex _ cl⟩
    have op : IsOpen (Z.map (restrictToConstants L) : Set (algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω)) := Subgroup.isOpen_of_mem_nhds _ ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨c, fun σ h => by
      obtain ⟨_, m, r⟩ := hc σ h
      obtain ⟨t, ht, z, hz, rfl⟩ := (Subgroup.normal_mul _ _).le m
      exact ⟨z, hz, AlgEquiv.ext fun w => Subtype.ext ((geometricGroup_fixes_algebraicClosure L ⟨t, ht⟩ (restrictToConstants L z w)).symm.trans (r w))⟩⟩)
    have jn : ∀ s : ProPGrothendieck.Ge L, j s.1 = 1 ↔ s ∈ MaxProPUnramifiedKernel L C p := fun s => by
      rw [← MonoidHom.mem_ker, jk]
      exact Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective
    have q := qt_hmH_of_trivial_on_Nu p C j jc fun s hs => (jn s).2 hs
    obtain ⟨_, _, -⟩ := compact_totallyDisconnected_proP_of_qt L q
    obtain ⟨⟨T, i, r⟩, c0⟩ := allCurveTowerCofinalLevels_holds p _ K Ω L C _ cv q
    refine x0_cof sp (c0 p2 (emb p _ K sp).1 (Subgroup.ext fun s => ?_) ⟨hmH j x, hmH j y, fun h => na ((jn _).1 ?_)⟩ T i r) fun B => ?_
    · rw [← jn, MonoidHom.mem_ker, Subtype.ext_iff]; rfl
    · have h' : j x * j y = j y * j x := congrArg Subtype.val h
      simp [h']
    · obtain ⟨U, u1, u2⟩ := exists_open_subgroup_fixing_finset_image (L := L) i B
      obtain ⟨d, hd⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 ((x0_img (continuous_restrictToConstants₂ L) zc op u1).mem_nhds ⟨1, ⟨one_mem Z, one_mem U⟩, map_one _⟩)
      refine ⟨d, fun σ h => ?_⟩
      obtain ⟨s, ⟨m, n⟩, rfl⟩ := hd σ h
      obtain ⟨τ, hτ⟩ := (isFieldOfKernel_of_represents_tower r).tau s
      refine ⟨τ, fun w => tower_aut_algebraMap_const_eq hτ _ _ rfl, fun v => (isFieldOfKernel_of_represents_tower r).conj hτ v _ ?_, fun z hz => i.toRingHom.injective ((hτ z).trans (u2 s n z hz))⟩
      obtain ⟨_, u, hu, rfl⟩ := v
      exact eq_mul_inv_of_mul_eq ((zm s).1 m u hu)
  · obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (cl.isOpen_compl.preimage (show Continuous fun w : Ω ≃ₐ[L] Ω => g * w⁻¹ by fun_prop)) (by simpa using hg)
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
    have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    refine ⟨(ProPGrothendieck.Ge L ⊔ Z) ⊔ N.toSubgroup, inferInstance, Subgroup.finiteIndex_of_le le_sup_right, le_sup_left, fun m => ?_⟩
    obtain ⟨a, ha, w, hw, rfl⟩ := (Subgroup.normal_mul _ _).le m
    exact n hw (by simpa using ha)
theorem x0_of (gs : ProPGrothendieck.HyperbolicCurves.SubPadicGaloisFieldClass) (sm : ProPGrothendieck.HyperbolicCurves.TrivialCentraliserInfiniteImageUp) : ProPGrothendieck.HyperbolicCurves.X0 := (fun _ _ => x0_holds) gs sm
end ProPGrothendieck.HyperbolicCurves
