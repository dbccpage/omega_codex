import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.FiniteLevelExtension

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois IntermediateField ProPGrothendieck.SurfaceActionLimitTower.C

section
variable {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Group Q] [TopologicalSpace Q]
theorem exists_tower_over_equiv_constants (p : ℕ) [Fact p.Prime] (P : Set ℕ) (T : BranchedGaloisCover k Q) (hT : TowerHasGroupType p P T) (σ : k ≃+* k') : ∃ (T' : BranchedGaloisCover k' Q) (J : T'.KK ≃+* T.KK), TowerHasGroupType p P T' ∧
    PlaceStabilizers k' T'.af = PlaceStabilizers k T.af ∧ (∀ c, J (algebraMap k' _ (σ c)) = algebraMap k _ c) ∧ ∀ d z, J (T'.af d z) = T.af d (J z) := by
  classical
  let iA : Algebra k' T.KK := ((algebraMap k T.KK).comp σ.symm.toRingHom).toAlgebra
  have he : ∀ c, algebraMap k' T.KK (σ c) = algebraMap k _ c := fun c => congrArg (algebraMap k T.KK) (σ.symm_apply_apply c)
  have hL : ProfiniteSurfaceGroupLocal.Lin k' T.af := ⟨fun d c => T.lin.1 d _, T.lin.2⟩
  have hm : ∀ z, z ∈ fx k' T.af ⊤ ↔ z ∈ fx k T.af ⊤ := fun z => by rw [mem_fixedField_top_iff₂ _ hL.1, mem_fixedField_top_iff₂ _ T.lin.1]
  let f : fx k T.af ⊤ →+* fx k' T.af ⊤ := (fx k T.af ⊤).subtype.codRestrict (fx k' T.af ⊤) fun z => (hm z.1).2 z.2
  have hf : Function.Bijective f := ⟨f.injective, fun z => ⟨⟨z.1, (hm _).1 z.2⟩, rfl⟩⟩
  have h3 : ∀ n, IsFunctionFieldOfGenus k (fx k T.af ⊤) n → IsFunctionFieldOfGenus k' (fx k' T.af ⊤) n := fun n => @genus_transport_of_ringEquiv k k' _ _ _ _ _ _ σ.toRingHom.toAlgebra σ.surjective _ _ _ _ _ _
    (RingEquiv.ofBijective f hf) (fun c => Subtype.ext (he c).symm) n
  let up : Place k T.KK → Place k' T.KK := fun O => ⟨O.1, fun c => O.2.1 (σ.symm c), O.2.2⟩
  let dn : Place k' T.KK → Place k T.KK := fun O => ⟨O.1, fun c => he c ▸ O.2.1 _, O.2.2⟩
  have h4 : ∀ S, IsRamifiedOnlyOver (k := k) T.af S → IsRamifiedOnlyOver (k := k') T.af (S.image up) := fun S H O d hd hO => by
    obtain ⟨O0, h0, g, hg⟩ := H (dn O) d hd hO
    exact ⟨up O0, Finset.mem_image_of_mem _ h0, g, hg⟩
  obtain ⟨n, hn⟩ := T.curveCondition
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨⟨T.KK, T.af, hL, T.inj, ⟨n, h3 n hn⟩, _, h4 S hS⟩, RingEquiv.refl _, ?_, ?_, he, fun _ _ => rfl⟩
  · rcases hT with ⟨g, a, b, h1, h2⟩ | ⟨r, h1, m, S', g1, g2, g3, g4⟩
    · exact Or.inl ⟨g, a, b, h1, h3 g h2.1, fun O d h => h2.2 (dn O) d h⟩
    · exact Or.inr ⟨r, h1, m, S'.image up, h3 m g1, g2.image _, (Nat.add_le_add_left Finset.card_image_le _).trans g3, h4 S' g4⟩
  · exact Set.ext fun H => ⟨fun ⟨O, h⟩ => ⟨dn O, h⟩, fun ⟨O, h⟩ => ⟨up O, h⟩⟩

theorem mem_and_prime_dvd_index_mem_of_ty {p : ℕ} [Fact p.Prime] {P : Set ℕ} {T : BranchedGaloisCover k Q} (hT : TowerHasGroupType p P T) :
    p ∈ P ∧ ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P := by
  rcases hT with ⟨g, a, b, h1, -⟩ | ⟨r, h1, -⟩
  · exact ⟨h1.2.1, h1.2.2.2⟩
  · exact ⟨h1.2.1, h1.2.2.2⟩
end

theorem exists_cv_nuS_le_ker (p : ℕ) [Fact p.Prime] {P : Set ℕ} {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω}
    [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hC : Cv L ∅) (hP : ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P)
    {h : Ge L →* Q} (hc : Continuous h) (hs : Function.Surjective h) {T : BranchedGaloisCover (algebraicClosure K Ω) Q} {e} (hR : Rep L h T e) :
    ∃ C, Cv L C ∧ NuS L C P ≤ h.ker := by
  obtain ⟨-, -, -, hi, -⟩ := geometricGroup_comparison p K Ω L ∅ hC
  have := hC.2.2.2.1
  have hL : ∀ a : L, (a : Ω) ∈ Set.range e := fun a => (hR.1 _).2 fun s _ => s.1.commutes a
  obtain ⟨u, hu⟩ := fin_hom (algebraMap L Ω) e.toRingHom hL
  replace hu : ∀ a, e (u a) = algebraMap L Ω a := hu
  have hf : ∀ d a, T.af d (u a) = u a := fun d a => by
    obtain ⟨s, rfl⟩ := hs d
    exact e.injective (show e _ = e _ by rw [hR.2, hu]; exact s.1.commutes a)
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨(fun O => O.1.comap u) '' (S : Set (Place (algebraicClosure K Ω) T.KK)), ⟨hC.1, hC.2.1, hC.2.2.1, this, S.finite_toSet.image _⟩, fun m hm => ?_⟩
  by_contra hm1
  obtain ⟨N, n4⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Q) (U := {h m}ᶜ) isOpen_compl_singleton
    fun e => hm1 e.symm
  refine n4 (a := h m) (Subgroup.mem_sInf.1 hm (N.toSubgroup.comap h) ⟨N.isNormal'.comap _, N.isOpen'.preimage hc, ?_, fun V hV hVC s hsV => ?_⟩) rfl
  · rw [N.toSubgroup.index_comap_of_surjective hs]
    exact hP N
  · obtain ⟨O, hO⟩ := rep_dn (L := L) e hL hV
    have : h s = 1 := by
      by_contra H
      obtain ⟨O0, h0, f, hf'⟩ := hS O (h s) H fun z => by rw [← hO, ← hO, hR.2]; exact (hi V hV s).2 hsV _
      refine hVC ⟨O0, h0, ValuationSubring.ext _ _ fun a => ?_⟩
      change u a ∈ O0.1 ↔ algebraMap L Ω a ∈ V
      rw [hf' (u a), hf, ← hO, hu]
    rw [Subgroup.mem_comap, this]
    exact N.toSubgroup.one_mem

theorem fixedField_fg_trdeg_one {k Q F E Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [Field Ω] [Algebra F Ω] {j : Q →* E} {π : E →* (k ≃ₐ[F] k)} (hπ : Function.Surjective π) (T : BranchedGaloisCover k Q) (Φ : E →* RingAut T.KK)
    (hΦ : ∀ e c, Φ e (algebraMap k _ c) = algebraMap k _ (π e c)) (hΦj : ∀ q, Φ (j q) = T.af q) (hO : ∀ z, IsOpen {e | Φ e z = z})
    (ε : T.KK →+* Ω) (M : IntermediateField F Ω) (hε : ∀ c, ε (algebraMap k _ (algebraMap F k c)) = algebraMap F Ω c)
    (hM : ∀ y, y ∈ M ↔ ∃ z, ε z = y ∧ ∀ e, Φ e z = z) : M.FG ∧ Algebra.trdeg F M = 1 ∧ algebraicClosure F M = ⊥ := by
  have : CharZero F := (algebraMap F k).charZero
  obtain ⟨u, hu⟩ := fin_hom (algebraMap M Ω) ε fun m => ((hM m.1).1 m.2).imp fun _ h => h.1
  have hf : ∀ e m, Φ e (u m) = u m := fun e m => by
    obtain ⟨z, hz, hz'⟩ := (hM m.1).1 m.2
    rw [ε.injective ((hu m).trans hz.symm), hz']
  have huc : ∀ c, u (algebraMap F M c) = algebraMap k _ (algebraMap F k c) := fun c => ε.injective ((hu _).trans (hε c).symm)
  let _ := u.toAlgebra
  let _ : Algebra F T.KK := ((algebraMap k _).comp (algebraMap F k)).toAlgebra
  have : IsScalarTower F k T.KK := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F M T.KK := IsScalarTower.of_algebraMap_eq fun c => (huc c).symm
  have : IsGalois M T.KK := isGalois_of_isOpen_stabiliser hO fun z hz => ⟨⟨_, (hM _).2 ⟨z, rfl, hz⟩⟩, ε.injective (hu _)⟩
  obtain ⟨n, hn⟩ := T.curveCondition
  obtain ⟨x, hx⟩ : ∃ x : M, Transcendental F x := by
    by_contra H
    have : Algebra.IsAlgebraic F M := ⟨fun x => not_not.1 fun h => H ⟨x, h⟩⟩
    obtain ⟨y, -, hy, -⟩ := (finiteOrbitsTranscendenceOne_holds k Q _ T.af T.lin).2.2 n hn
    exact hy (((Algebra.IsAlgebraic.trans F M T.KK).isAlgebraic y).tower_top k)
  let v : M →+* fx k T.af ⊤ := u.codRestrict _ fun m => (mem_fixedField_top_iff₂ _ T.lin.1 _).2 fun d => by rw [← hΦj, hf]
  have hv : Transcendental k (v x) := fun H => hx <| (isAlgebraic_algebraMap_iff u.injective).1
    ((IntermediateField.isAlgebraic_iff.1 H).restrictScalars F)
  have : FiniteDimensional k⟮v x⟯ (fx k T.af ⊤) := by
    obtain ⟨_, _, _, -⟩ := hn
    exact (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds k _ _ hv).1
  have : Finite (Field.Emb F⟮x⟯ M) := by
    obtain ⟨ι, hι⟩ := exists_ringHom_extend_of_isAlgebraic₂ (L := T.KK) (algebraMap M (AlgebraicClosure M))
    refine (Set.finite_range_iff (f := fun φ : Field.Emb F⟮x⟯ M => AlgHom.toRingHom φ) AlgHom.coe_ringHom_injective).1 ?_
    refine ((finite_ringHom_agree_on_adjoin (k := k) (v x) (ι.comp (fx k T.af ⊤).subtype)).image (·.comp v)).subset ?_
    rintro _ ⟨φ, rfl⟩
    obtain ⟨τ, hτ⟩ := exists_ringHom_extend_of_isAlgebraic₂ (L := T.KK) (AlgHom.toRingHom φ)
    have h1 : ∀ z : F⟮x⟯, τ (u z) = ι (u z) := fun z => (hτ z).trans ((AlgHom.commutes φ z).trans
      ((IsScalarTower.algebraMap_apply F⟮x⟯ M _ z).trans (hι z).symm))
    obtain ⟨σ, hσ⟩ := exists_algEquiv_comp_eq₂ (F := F) (τ.comp (algebraMap k _)) (ι.comp (algebraMap k _)) fun c => by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← huc]
      exact h1 (algebraMap F _ c)
    obtain ⟨e, rfl⟩ := hπ σ
    refine ⟨τ.comp ((Φ e).toRingHom.comp (fx k T.af ⊤).subtype), ⟨fun c => ?_, ?_⟩, RingHom.ext fun m => ?_⟩
    · exact (congrArg τ (hΦ e c)).trans (hσ c)
    · exact (congrArg τ (hf e x)).trans (h1 ⟨x, mem_adjoin_simple_self F x⟩)
    · exact (congrArg τ (hf e m)).trans (hτ m)
  have : CharZero F⟮x⟯ := charZero_of_injective_algebraMap (algebraMap F _).injective
  have : FiniteDimensional F⟮x⟯ M := finiteDimensional_of_finite_emb
  refine ⟨essFiniteType_iff.1 (essFiniteType_and_trdeg_eq_one hx).1, (essFiniteType_and_trdeg_eq_one hx).2, eq_bot_iff.2 fun m hm => ?_⟩
  obtain ⟨s, hs⟩ := fin_cl (IsScalarTower.toAlgHom F k T.KK)
  obtain ⟨c, hc⟩ := s.surjective ⟨u m, mem_algebraicClosure_iff.2 (mem_algebraicClosure_iff.1 hm).algebraMap⟩
  have hc' : algebraMap k _ c = u m := (hs c).symm.trans (congrArg Subtype.val hc)
  have : IsAlgClosure F k := ⟨inferInstance, inferInstance⟩
  obtain ⟨d, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) c).2 fun σ => by
    obtain ⟨e, rfl⟩ := hπ σ
    exact (algebraMap k T.KK).injective (by rw [← hΦ e, hc', hf])
  exact mem_bot.2 ⟨d, u.injective ((huc d).trans hc')⟩

theorem curveTower_FN : F0 → TowerFixedField₂ := by
  intro hF p _ k Q _ _ _ _ _ _ _ _ _ hp hι F E _ _ _ _ _ _ _ _ j π κ _ ⟨hjc, hj, _, _, hk, _⟩ hπ P T Φ hT ⟨hΦ, hO⟩ hΦj
  replace hΦj : ∀ q, Φ (j q) = T.af q := fun q => DFunLike.congr_fun hΦj q
  have hi : Function.Injective Φ := (injective_iff_map_eq_one Φ).2 fun e he => by
    have h1 : e ∈ π.ker := AlgEquiv.ext fun c => (algebraMap k T.KK).injective (by rw [← hΦ e, he]; rfl)
    obtain ⟨q, rfl⟩ := hk ▸ h1
    rw [hΦj, ← map_one T.af] at he
    rw [T.inj he, map_one]
  obtain ⟨Ω, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra T.KK Ω), IsAlgClosed Ω ∧ Algebra.IsAlgebraic T.KK Ω :=
    ⟨AlgebraicClosure T.KK, inferInstance, inferInstance, inferInstance, inferInstance⟩
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap k T.KK).injective
  have : CharZero F := (algebraMap F k).charZero
  obtain ⟨_, θ, hθ⟩ : ∃ (_ : Algebra F Ω) (θ : k →ₐ[F] Ω), ∀ c, θ c = algebraMap T.KK Ω (algebraMap k _ c) := by
    let _ : Algebra F Ω := (((algebraMap T.KK Ω).comp (algebraMap k _)).comp (algebraMap F k)).toAlgebra
    exact ⟨inferInstance, ⟨(algebraMap T.KK Ω).comp (algebraMap k _), fun _ => rfl⟩, fun _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField F Ω, ∀ y, y ∈ M ↔ ∃ z, algebraMap T.KK Ω z = y ∧ ∀ e, Φ e z = z :=
    ⟨{ carrier := {y | ∃ z, algebraMap T.KK Ω z = y ∧ ∀ e, Φ e z = z}
       mul_mem' := fun ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => ⟨x * y, by rw [map_mul, hx, hy], fun e => by rw [map_mul, hx', hy']⟩
       add_mem' := fun ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ => ⟨x + y, by rw [map_add, hx, hy], fun e => by rw [map_add, hx', hy']⟩
       algebraMap_mem' := fun c => ⟨_, (hθ _).symm.trans (θ.commutes c), fun e => by rw [hΦ e, AlgEquiv.commutes]⟩
       inv_mem' := fun _ ⟨x, hx, hx'⟩ => ⟨x⁻¹, by rw [map_inv₀, hx], fun e => by rw [map_inv₀, hx']⟩ }, fun _ => Iff.rfl⟩
  obtain ⟨c1, c2, c3⟩ := fixedField_fg_trdeg_one hπ T Φ hΦ hΦj hO (algebraMap T.KK Ω) M (fun c => (hθ _).symm.trans (θ.commutes c)) hM
  obtain ⟨u, hu⟩ := fin_hom (algebraMap M Ω) (algebraMap T.KK Ω) fun m => ((hM m.1).1 m.2).imp fun _ h => h.1
  let _ := u.toAlgebra
  have : IsScalarTower M T.KK Ω := IsScalarTower.of_algebraMap_eq fun m => (hu m).symm
  obtain ⟨c4, i, hic, his, hie, hif⟩ := fin_gal (M := M) (Ω := Ω) Φ hi hO
    (fun z hz => ⟨⟨_, (hM _).2 ⟨z, rfl, hz⟩⟩, (algebraMap T.KK Ω).injective (hu _)⟩) fun e m => by
      obtain ⟨z, hz, hz'⟩ := (hM m.1).1 m.2
      have : algebraMap M T.KK m = z := (algebraMap T.KK Ω).injective ((hu m).trans hz.symm)
      rw [this, hz']
  have hC : Cv M ∅ := ⟨c1, c2, c3, c4, Set.finite_empty⟩
  have hπi : ∀ s y, θ (π (i s) y) = s (θ y) := fun s y => by rw [hθ, hθ, ← hie, hΦ]
  obtain ⟨σ, hσ⟩ := fin_cl θ
  have hG : ∀ s, s ∈ Ge M ↔ i s ∈ j.range := fun s => by
    rw [← hk, mem_Ge_iff_fixes_algebraic]
    refine ⟨fun H => AlgEquiv.ext fun c => θ.injective ?_, fun H x hx => ?_⟩
    · exact (hπi s c).trans (H _ ((Algebra.IsAlgebraic.isAlgebraic c).algHom θ))
    · obtain ⟨c, hc⟩ := σ.surjective ⟨x, mem_algebraicClosure_iff.2 hx⟩
      obtain rfl : θ c = x := (hσ c).symm.trans (congrArg Subtype.val hc)
      rw [← hπi, MonoidHom.mem_ker.1 H]
      rfl
  obtain ⟨h, hh⟩ := fin_grp (i.comp (Ge M).subtype) j hj fun s => (hG s.1).1 s.2
  replace hh : ∀ s : Ge M, j (h s) = i s.1 := hh
  have hc : Continuous h := by
    rw [(hjc.isClosedEmbedding hj).isInducing.continuous_iff]
    exact (hic.comp continuous_subtype_val).congr fun s => (hh s).symm
  have hs : Function.Surjective h := fun q => by
    obtain ⟨s, e⟩ := his (j q)
    exact ⟨⟨s, (hG s).2 ⟨q, e.symm⟩⟩, hj ((hh _).trans e)⟩
  have hker : i.ker = h.ker.map (Ge M).subtype := by
    ext s
    refine ⟨fun H => ⟨⟨s, (hG s).2 ⟨1, (map_one j).trans H.symm⟩⟩, hj ((hh _).trans (H.trans (map_one j).symm)), rfl⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩
    exact (hh t).symm.trans ((congrArg j ht).trans (map_one j))
  have : CharZero (algebraicClosure F Ω) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have : IsAlgClosed (algebraicClosure F Ω) := IsAlgClosed.of_ringEquiv k _ σ
  obtain ⟨T', J, hT', hSb, hJ, hJa⟩ := exists_tower_over_equiv_constants p P T hT σ
  let e : T'.KK →ₐ[algebraicClosure F Ω] Ω := ⟨(algebraMap T.KK Ω).comp J.toRingHom, fun c => by
    obtain ⟨c, rfl⟩ := σ.surjective c
    exact (congrArg (algebraMap T.KK Ω) (hJ c)).trans ((hθ c).symm.trans (hσ c).symm)⟩
  have he : ∀ z, e z = algebraMap T.KK Ω (J z) := fun _ => rfl
  have h2 : ∀ s z, e (T'.af (h s) z) = s.1 (e z) := fun s z => by rw [he, he, hJa, ← hΦj, hh, hie]
  have hR : Rep M h T' e := by
    refine ⟨fun x => ⟨?_, fun H => ?_⟩, h2⟩
    · rintro ⟨z, rfl⟩ s hs
      rw [← h2, MonoidHom.mem_ker.1 hs, map_one]
      rfl
    · obtain ⟨z, rfl⟩ := hif x fun s hs => by
        obtain ⟨t, ht, rfl⟩ := hker.le hs
        exact H t ht
      exact ⟨J.symm z, by rw [he, J.apply_symm_apply]⟩
  obtain ⟨C, hC', hN⟩ := exists_cv_nuS_le_ker p hC (mem_and_prime_dvd_index_mem_of_ty hT).2 hc hs hR
  obtain ⟨D, hD⟩ := (hF p P F Ω Q M C h hp (mem_and_prime_dvd_index_mem_of_ty hT).1 (hι.map (·.comp σ.symm.toRingHom)) hC' hc hs hN T' e hR).2 (hker ▸ i.normal_ker) hT'
  exact ⟨Ω, _, _, inferInstance, M, D, θ, h, i, hSb ▸ hD, hic, his, hh, hπi⟩
end ProPGrothendieck.TowerLevels₃
