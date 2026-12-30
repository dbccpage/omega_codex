import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
set_option autoImplicit false
open IntermediateField
noncomputable section
namespace ArtinGaloisProofs.e_towers

theorem coatom_index {G : Type} [Group G] [Finite G] (M : Subgroup G) (hM : IsCoatom M) (hn : M.Normal) :
    M.index.Prime := by
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.2 hM.1
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
    (show Nat.card (G ⧸ M) ≠ 1 from Finite.one_lt_card.ne')
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have hz : (Subgroup.zpowers x).comap (QuotientGroup.mk' M) = ⊤ := by
    refine hM.2 _ (lt_of_le_of_ne (fun g hg => ?_) fun e => ?_)
    · rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 hg]
      exact one_mem _
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M x
      have hg : g ∈ M := by rw [e]; exact Subgroup.mem_zpowers _
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 hg, orderOf_one] at hx
      exact hp.ne_one hx.symm
  have hz' : Subgroup.zpowers x = ⊤ :=
    Subgroup.comap_injective (QuotientGroup.mk'_surjective M) (hz.trans (Subgroup.comap_top _).symm)
  rw [Subgroup.index_eq_card, ← Subgroup.card_top, ← hz', Nat.card_zpowers, hx]
  exact hp

theorem grp_step {G : Type} [Group G] [Finite G] (H : Subgroup G) (hH : H ≠ ⊤)
    (h : Group.IsNilpotent G ∨ (Group.IsSolvable G ∧ H = ⊥)) :
    ∃ M : Subgroup G, H ≤ M ∧ M.Normal ∧ M.index.Prime := by
  rcases h with h | ⟨h, rfl⟩
  · obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
    have hn := Subgroup.NormalizerCondition.normal_of_coatom M (Group.normalizerCondition_of_isNilpotent (G := G)) hM
    exact ⟨M, hle, hn, coatom_index M hM hn⟩
  · have : Nontrivial G := by
      by_contra hc
      rw [not_nontrivial_iff_subsingleton] at hc
      exact hH (Subsingleton.elim _ _)
    obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom (commutator G)).resolve_left
      (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
    have hn : M.Normal := ⟨fun m hm g => by
      have h1 : g * m * g⁻¹ * m⁻¹ ∈ M :=
        hle (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top m))
      simpa using M.mul_mem h1 hm⟩
    exact ⟨M, bot_le, hn, coatom_index M hM hn⟩

theorem field_step {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra K L] [Algebra F L]
    [IsScalarTower F K L] [FiniteDimensional F L] [IsGalois F L] (hK : Module.finrank F K ≠ 1)
    (h : Group.IsNilpotent (L ≃ₐ[F] L) ∨
      (Group.IsSolvable (L ≃ₐ[F] L) ∧ Function.Surjective (algebraMap K L))) :
    ∃ E : IntermediateField F K, IsGalois F E ∧ (Module.finrank F E).Prime := by
  let f : K →ₐ[F] L := IsScalarTower.toAlgHom F K L
  have hH : f.fieldRange.fixingSubgroup ≠ ⊤ := fun e => by
    have e1 := IsGalois.fixedField_fixingSubgroup f.fieldRange
    rw [e, IsGalois.fixedField_top] at e1
    exact hK ((AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.trans
      (by rw [← IntermediateField.finrank_bot (F := F) (E := L), e1]; rfl))
  obtain ⟨M, hle, hn, hp⟩ := grp_step f.fieldRange.fixingSubgroup hH (h.imp id fun hs => ⟨hs.1, by
    rw [AlgHom.fieldRange_eq_top.2 hs.2, IntermediateField.fixingSubgroup_top]⟩)
  have hsub : fixedField M ≤ f.fieldRange := by
    have := IntermediateField.fixedField_antitone hle
    rwa [IsGalois.fixedField_fixingSubgroup] at this
  have hmap : ((fixedField M).comap f).map f = fixedField M := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hsub hy
      exact ⟨x, hy, rfl⟩
  let e : ((fixedField M).comap f) ≃ₐ[F] fixedField M :=
    (IntermediateField.equivMap _ f).trans (IntermediateField.equivOfEq hmap)
  have := IsGalois.of_fixedField_normal_subgroup M
  refine ⟨_, IsGalois.of_algEquiv e.symm, ?_⟩
  rwa [e.toLinearEquiv.finrank_eq, IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.fixingSubgroup_fixedField]

theorem tower {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra K L] [Algebra F L]
    [IsScalarTower F K L] [FiniteDimensional F L] [IsGalois F L]
    (h : Group.IsNilpotent (L ≃ₐ[F] L) ∨
      (Group.IsSolvable (L ≃ₐ[F] L) ∧ Function.Surjective (algebraMap K L))) :
    SolubleTowers.IsTower F K := by
  have : FiniteDimensional F K :=
    Module.Finite.of_injective (IsScalarTower.toAlgHom F K L).toLinearMap (algebraMap K L).injective
  suffices hs : ∀ n (E : IntermediateField F K), Module.finrank E K = n →
      Relation.ReflTransGen (fun E E' : IntermediateField F K => ∃ h : E ≤ E',
        IsGalois E (extendScalars h) ∧ (Module.finrank E (extendScalars h)).Prime) E ⊤ from hs _ ⊥ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hE
    by_cases ht : E = ⊤
    · exact ht ▸ Relation.ReflTransGen.refl
    have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite F E L
    have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
    let r : (L ≃ₐ[E] L) →* (L ≃ₐ[F] L) :=
      { toFun := AlgEquiv.restrictScalars F, map_one' := rfl, map_mul' := fun _ _ => rfl }
    have hr : Function.Injective r := AlgEquiv.restrictScalars_injective F
    have h' : Group.IsNilpotent (L ≃ₐ[E] L) ∨
        (Group.IsSolvable (L ≃ₐ[E] L) ∧ Function.Surjective (algebraMap K L)) := by
      rcases h with h | ⟨h, hj⟩
      · exact Or.inl (Subgroup.isNilpotent_of_ker_le_center r
          (by rw [(MonoidHom.ker_eq_bot_iff r).2 hr]; exact bot_le))
      · exact Or.inr ⟨Group.isSolvable_of_isSolvable_injective (f := r) hr, hj⟩
    obtain ⟨E', hg, hp⟩ := field_step (F := E) (K := K) (L := L)
      (fun e => ht (IntermediateField.finrank_eq_one_iff_eq_top.1 e)) h'
    have hle : E ≤ E'.restrictScalars F := fun x hx => E'.algebraMap_mem (⟨x, hx⟩ : E)
    have hx : extendScalars hle = E' := SetLike.ext fun _ => Iff.rfl
    refine Relation.ReflTransGen.head ⟨hle, ?_, ?_⟩ (ih _ ?_ _ rfl)
    · rw [hx]; exact hg
    · rw [hx]; exact hp
    · change Module.finrank E' K < n
      have hm := Module.finrank_mul_finrank E E' K
      have hpos : 0 < Module.finrank E' K := Module.finrank_pos
      have := hp.two_le
      rw [← hE, ← hm]
      nlinarith

end ArtinGaloisProofs.e_towers

theorem ArtinGalois.EN.nTowers_holds : ArtinGalois.EN.NTowers := by
  intro F K L _ _ _ _ _ _ _ _ _ _ _
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  exact ⟨fun h => ArtinGaloisProofs.e_towers.tower (L := L) (Or.inl h),
    fun h => ArtinGaloisProofs.e_towers.tower (L := L) (Or.inr ⟨h, fun x => ⟨x, rfl⟩⟩)⟩

end
