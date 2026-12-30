import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.FreeActionUnramified

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois IntermediateField

theorem exists_ringHom_extend_of_isAlgebraic₂ {M L Ω : Type} [Field M] [Field L] [Field Ω] [IsAlgClosed Ω] [Algebra M L] [Algebra.IsAlgebraic M L] (φ : M →+* Ω) :
    ∃ τ : L →+* Ω, ∀ m, τ (algebraMap M L m) = φ m := by
  let _ := φ.toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[M] Ω).toRingHom, (IsAlgClosed.lift : L →ₐ[M] Ω).commutes⟩

theorem exists_algEquiv_comp_eq₂ {F k Ω : Type} [Field F] [Field k] [IsAlgClosed k] [Field Ω] [Algebra F k] [Algebra.IsAlgebraic F k] (τ ι : k →+* Ω)
    (h : ∀ c, τ (algebraMap F k c) = ι (algebraMap F k c)) : ∃ σ : k ≃ₐ[F] k, ∀ c, τ (σ c) = ι c := by
  let _ : Algebra F Ω := (ι.comp (algebraMap F k)).toAlgebra
  obtain ⟨s, hs⟩ := fin_cl (F := F) ⟨τ, h⟩
  obtain ⟨t, ht⟩ := fin_cl (F := F) ⟨ι, fun _ => rfl⟩
  have key : ∀ c, τ (s.symm (t c)) = ι c := fun c =>
    (hs _).symm.trans ((congrArg Subtype.val (s.apply_symm_apply _)).trans (ht c))
  exact ⟨AlgEquiv.ofRingEquiv (f := t.trans s.symm) fun c => τ.injective ((key _).trans (h c).symm), key⟩

theorem finite_ringHom_agree_on_adjoin {k N Ω : Type} [Field k] [Field N] [Algebra k N] [Field Ω] (x : N) [FiniteDimensional k⟮x⟯ N] (ι : N →+* Ω) :
    {ψ : N →+* Ω | (∀ c, ψ (algebraMap k N c) = ι (algebraMap k N c)) ∧ ψ x = ι x}.Finite := by
  let _ : Algebra k⟮x⟯ Ω := (ι.comp (algebraMap k⟮x⟯ N)).toAlgebra
  refine (Set.finite_range fun f : N →ₐ[k⟮x⟯] Ω => f.toRingHom).subset fun ψ h => ⟨⟨ψ, fun ⟨z, hz⟩ => ?_⟩, rfl⟩
  change ψ z = ι z
  induction hz using adjoin_induction with
  | mem y hy => exact hy ▸ h.2
  | algebraMap c => exact h.1 c
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem finiteDimensional_of_finite_emb {A M : Type} [Field A] [CharZero A] [Field M] [Algebra A M] [h : Finite (Field.Emb A M)] : FiniteDimensional A M := by
  have : Algebra.IsAlgebraic A M := by
    by_contra H
    have := Algebra.transcendental_iff_not_isAlgebraic.2 H
    exact not_finite (Field.Emb A M)
  refine Module.rank_lt_aleph0_iff.1 (lt_of_not_ge fun H => ?_)
  have h1 := Cardinal.lt_aleph0_iff_finite.2 h
  rw [Field.Emb.cardinal_eq_two_pow_rank H] at h1
  exact (H.trans_lt ((Cardinal.cantor _).trans h1)).false

theorem essFiniteType_and_trdeg_eq_one {F M : Type} [Field F] [Field M] [Algebra F M] {x : M} (hx : Transcendental F x) [FiniteDimensional F⟮x⟯ M] :
    Algebra.EssFiniteType F M ∧ Algebra.trdeg F M = 1 := by
  have : Algebra.EssFiniteType F F⟮x⟯ := essFiniteType_iff.2 ⟨{x}, by rw [Finset.coe_singleton]⟩
  refine ⟨Algebra.EssFiniteType.comp F F⟮x⟯ M, ?_⟩
  have h1 : AlgebraicIndependent F fun _ : Unit => x := algebraicIndependent_unique_type_iff.2 hx
  have h2 := h1.isTranscendenceBasis_iff_isAlgebraic.2 (by
    rw [Set.range_const, ← isAlgebraic_adjoin_iff_top]
    infer_instance)
  rw [← h2.cardinalMk_eq_trdeg, Cardinal.mk_unit]

theorem allFiniteLevelExtension_holds : allFiniteLevelExtension := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b F E _ _ _ _ _ _ _ _ j π κ _ _ _ _ _ _ hπ _ _ T Φ hΦ hΦj hO Ω _ _ ε M hε hM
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
    · exact (congrArg τ ((hΦ e).1 c)).trans (hσ c)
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
    exact (algebraMap k T.KK).injective (by rw [← (hΦ e).1, hc', hf])
  exact mem_bot.2 ⟨d, u.injective ((huc d).trans hc')⟩

theorem allFiniteLevelExtension_of : allTowerSecondProperty → allFiniteLevelExtension := fun _ => allFiniteLevelExtension_holds
theorem fin_of' (h : allTowerAction) : allTowerFiniteness := fin_of h allFiniteLevelExtension_holds
end ProPGrothendieck.SurfaceActionLimitTower.C
