import Gln.AnabelianGeometry.SectionConjecture.Specialisation.KummerCoverGoodReduction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.OneBranchPointSpecialisation
open scoped IntermediateField Classical
open Filter Module

variable {Ω κ F F' L L' : Type} [Field Ω] [Field κ] [Field F] [Field F'] [Field L] [Field L'] [Algebra Ω F] [Algebra κ F']
  [Algebra Ω L] [Algebra κ L'] {ρ : Red Ω κ} {R : Red F F'} {S : Red L L'} {t : F} {t' : F'}

theorem specialisation_comap (i : F →ₐ[Ω] L) (j : F' →ₐ[κ] L') (h : ∀ a b, R.Sends a b → S.Sends (i a) (j b)) {c : ValuationSubring L}
    {c' : ValuationSubring L'} (hs : S.SpecialisesTo₃ ρ (i t) c c') : R.SpecialisesTo₃ ρ t (c.comap (i : F →+* L)) (c'.comap (j : F' →+* L')) := by
  intro y y' a hy hy' ha
  have hm : ∀ b : Algebra.adjoin Ω {t}, ((i : F →+* L).comp (algebraMap _ F)) b ∈ Algebra.adjoin Ω {i t} := fun b => by
    rw [← AlgHom.map_adjoin_singleton]
    exact ⟨b, b.2, rfl⟩
  obtain ⟨a', h1, h2⟩ := hs (i y) (j y') a (hy.map_of_comp_eq (RingHom.codRestrict _ _ hm) (i : F →+* L) rfl) (h _ _ hy')
    (by simpa using (mem_nonunits_comap _ _).1 ha)
  exact ⟨a', h1, (mem_nonunits_comap _ _).2 (by simpa using h2)⟩

variable [IsAlgClosed Ω] [IsAlgClosed κ] [Algebra F L] [IsScalarTower Ω F L] [Algebra F' L'] [IsScalarTower κ F' L']
  [FiniteDimensional F L]

theorem exists_specialisation_stabiliser_le (hRR : RiemannRochStatement) (hB : Basics) (h0 : I0) (h1 : I1) (hR : R.Good ρ t t') {η : Place Ω F} {x : Place κ F'} (ht : t ∈ η.1)
    (hs : R.SpecialisesTo₃ ρ t η.1 x.1) (hS : S.Good ρ (algebraMap F L t) (algebraMap F' L' t')) {e} (he : Lifts R L L' S e)
    {c : ValuationSubring L} (hc : c.comap (algebraMap F L) = η.1) :
    ∃ c' : ValuationSubring L', c'.comap (algebraMap F' L') = x.1 ∧ (stab F c).map e.toMonoidHom ≤ stab F' c' := by
  obtain ⟨a, ha, hta⟩ := (value_t hRR hR.toConst η x ht hs).1
  obtain ⟨_, -⟩ := finite_up hB h0 hR he.onto he.above
  obtain ⟨c', hc', hu⟩ := h1.sp Ω κ L L' ρ S _ _ ⟨c, isPlace_of_comap (F := F) (hc ▸ η.2)⟩ hS ⟨a, ha, by
    rw [IsScalarTower.algebraMap_apply Ω F L, ← map_sub, ← mem_nonunits_comap, hc]; exact hta⟩
  refine ⟨c'.1, ?_, ?_⟩
  · have h2 := specialisation_comap (IsScalarTower.toAlgHom Ω F L) (IsScalarTower.toAlgHom κ F' L') he.above.2 hc'
    have h3 := (h1.sp Ω κ F F' ρ R t t' η hR ⟨a, ha, hta⟩).unique
      (y₁ := ⟨_, ((hB.index κ F' L' ((i0_one h0 hR.toConst).curve 0).1).2 c').2.1⟩) (hc ▸ h2) hs
    exact congrArg Subtype.val h3
  · rintro _ ⟨σ, hσ, rfl⟩
    have h2 := specialisation_comap (t := algebraMap F L t) (c := c) (c' := c'.1) (ρ := ρ) (σ.restrictScalars Ω).toAlgHom
      ((e σ).restrictScalars κ).toAlgHom (he.act σ) (by simpa using hc')
    have h3 : c.comap ((σ.restrictScalars Ω).toAlgHom : L →+* L) = c := SetLike.ext hσ
    rw [h3] at h2
    have h4 := hu ⟨_, ⟨fun h => c'.2.ne (top_le_iff.1 fun b _ => by
      obtain ⟨b, rfl⟩ := (e σ).surjective b
      exact (SetLike.ext_iff.1 h b).2 trivial), fun a => by
        change (e σ).restrictScalars κ (algebraMap κ L' a) ∈ c'.1
        rw [AlgEquiv.commutes]; exact c'.2.mem a⟩⟩ h2
    exact SetLike.ext_iff.1 (congrArg Subtype.val h4)

theorem main_at (hRR : RiemannRochStatement) (hHu : Hurwitz) (hB : Basics) (hBe : Bertini) (h0 : I0) (h1 : I1) (hR1 : R1) [CharZero Ω] [IsGalois F L]
    (hA : Arch ρ.W) (hR : R.Good ρ t t') {η : Place Ω F} {x : Place κ F'} (ht : t ∈ η.1) (hs : R.SpecialisesTo₃ ρ t η.1 x.1)
    (hn : (finrank F L : κ) ≠ 0) (hU : UnramifiedOff Ω L {η.1}) (onto : Function.Surjective S.r)
    (above : S.Over R (algebraMap F L) (algebraMap F' L')) (y : Place κ F') (hxy : x ≠ y) :
    ∃ e, Lifts R L L' S e ∧ (∀ w : ValuationSubring L', w.comap (algebraMap F' L') = y.1 → stab F' w = ⊥) ∧
      Subgroup.map e.toMonoidHom '' cusps {η.1} = cusps {x.1} := by
  have hn0 : finrank F L ≠ 0 := finrank_pos.ne'
  obtain ⟨h, h', H⟩ := exists_isKummerCoverFunction hRR hB hBe h0 h1 hR η x y hxy ht hs hn0
  obtain ⟨F₁, M, _, _, _, _, _, _, _, _, _, _, _, z, hz, hle, hgen, hM⟩ := exists_tower (k := Ω) (L := L) h hn0
  let : Algebra Ω F₁ := ((algebraMap F F₁).comp (algebraMap Ω F)).toAlgebra
  let : Algebra Ω M := ((algebraMap F M).comp (algebraMap Ω F)).toAlgebra
  have : IsScalarTower Ω F F₁ := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Ω F M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Ω F₁ M := .of_algebraMap_eq fun _ => IsScalarTower.algebraMap_apply F F₁ M _
  have : FiniteDimensional F F₁ := .left F F₁ M
  have : FiniteDimensional F₁ M := .right F F₁ M
  have : IsGalois F₁ M := .tower_top_of_isGalois F F₁ M
  obtain ⟨F₁', _, _, R₁, onto₁, above₁⟩ := exists_red hR.onto (algebraMap F F₁)
  let : Algebra κ F₁' := ((algebraMap F' F₁').comp (algebraMap κ F')).toAlgebra
  have : IsScalarTower κ F' F₁' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨hd, hd', ⟨e₁, he₁⟩, hR₁, hη, hy⟩ := kummer_good hRR hHu hB h0 h1 hR hn H onto₁ above₁ hz hle hgen
  have hfix : ∀ {A B C : Type} [Field A] [Field B] [Field C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
      [Normal A B] (σ : C ≃ₐ[A] C), AlgEquiv.restrictNormalHom B σ = 1 ↔ ∀ b, σ (algebraMap B C b) = algebraMap B C b :=
    fun σ => ⟨fun h b => by rw [← res_apply, h]; rfl, fun h => AlgEquiv.ext fun b => RingHom.injective (algebraMap _ _)
      ((res_apply σ b).trans (h b))⟩
  have hcc : ∀ {A B C : Type} [Field A] [Field B] [Field C] [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
      (w : ValuationSubring C), (w.comap (algebraMap B C)).comap (algebraMap A B) = w.comap (algebraMap A C) :=
    fun w => by rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hMn : (finrank F M : κ) ≠ 0 := fun h2 => by
    obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_injective ((AlgEquiv.restrictNormalHom (F := F) (K₁ := M) L).prod
      (AlgEquiv.restrictNormalHom F₁)) ((injective_iff_map_eq_one _).2 fun σ hσ =>
        hM σ ((hfix σ).1 (congrArg Prod.fst hσ)) ((hfix σ).1 (congrArg Prod.snd hσ)))
    simp only [Nat.card_prod, IsGalois.card_aut_eq_finrank, hd] at hc
    exact mul_ne_zero hn hn (by rw [← Nat.cast_mul, hc, Nat.cast_mul, h2, zero_mul])
  have hpow : ∀ σ : M ≃ₐ[F] M, σ ^ finrank F L = 1 := fun σ => hM _
    ((hfix _).1 (by rw [map_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']))
    ((hfix _).1 (by rw [map_pow, ← hd, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']))
  have hcard : ∀ w : ValuationSubring M, w.comap (algebraMap F M) = η.1 →
      Nat.card ((stab F w).map (AlgEquiv.restrictNormalHom F₁)) = finrank F L := fun w hw => by
    rw [← stab_comap hB, hη _ (by rw [hcc, hw])]
  have hUM : UnramifiedOff Ω M (∅ : Set (ValuationSubring F₁)) := fun w hw _ => by
    have hp : IsPlace Ω w := isPlace_of_comap hw
    refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
    have hσ' : σ.restrictScalars F ∈ stab F w := hσ
    suffices σ.restrictScalars F = 1 from AlgEquiv.ext fun a => DFunLike.congr_fun this a
    by_cases hw' : w.comap (algebraMap F M) = η.1
    · have := (hB.galois Ω F M hR.curve ⟨w, hp⟩).2.2 inferInstance
      have h2 : Nat.card (stab F w) ∣ finrank F L := by
        rw [← IsCyclic.exponent_eq_card]
        exact Monoid.exponent_dvd_of_forall_pow_eq_one fun τ => Subtype.ext (hpow τ.1)
      have h3 := (MonoidHom.subgroupMap_surjective (AlgEquiv.restrictNormalHom F₁) (stab F w)).bijective_of_nat_card_le
        (by rw [hcard w hw']; exact Nat.le_of_dvd finrank_pos h2)
      exact congrArg Subtype.val ((injective_iff_map_eq_one _).1 h3.1 ⟨_, hσ'⟩ (Subtype.ext ((hfix _).2 σ.commutes)))
    · have h2 := hU (w.comap (algebraMap L M)) (by rw [hcc]; exact ((hB.index Ω F M hR.curve).2 ⟨w, hp⟩).2.1) (by rwa [hcc])
      rw [stab_comap hB] at h2
      exact hM _ ((hfix _).1 ((Subgroup.eq_bot_iff_forall _).1 h2 _ ⟨_, hσ', rfl⟩)) σ.commutes
  obtain ⟨M', _, _, _, _, T, e₂, he₂, hT, hUM'⟩ := hR1 Ω κ F₁ F₁' M ρ R₁ _ _ hA hR₁ (fun h2 => hMn (by
    rw [← finrank_mul_finrank F F₁ M, Nat.cast_mul, h2, mul_zero])) hUM
  let : Algebra F' M' := ((algebraMap F₁' M').comp (algebraMap F' F₁')).toAlgebra
  have : IsScalarTower F' F₁' M' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ F' M' := .of_algebraMap_eq fun _ => IsScalarTower.algebraMap_apply κ F₁' M' _
  have aboveT : T.Over R (algebraMap F M) (algebraMap F' M') := by
    rw [IsScalarTower.algebraMap_eq F F₁ M]; exact over_trans above₁ he₂.above
  obtain ⟨E, hE⟩ := lifts_up hB h0 hR he₂.onto aboveT hMn fun W hW => he₂.unique W (he₁.unique _ (by rw [hcc, hW]))
  have hL : ∀ W : ValuationSubring L, W.comap (algebraMap F L) = R.W → T.W.comap (algebraMap L M) = W := fun W hW => by
    obtain ⟨W', rfl⟩ := exists_ext (algebraMap L M) W
    rw [hE.unique W' (by rw [← hW, hcc])]
  obtain ⟨e, he⟩ := lifts_up hB h0 hR onto above hn fun W hW => (hL W hW).symm.trans (hL _ above.1)
  obtain ⟨j, hj⟩ := exists_over onto T (algebraMap L M) (hL _ above.1)
  let := j.toAlgebra
  have : IsScalarTower F' L' M' := .of_algebraMap_eq' (over_unique hR.onto aboveT (by
    rw [IsScalarTower.algebraMap_eq F L M]; exact over_trans above hj))
  have := he.galois
  have := he₁.galois
  have := hE.galois
  obtain ⟨_, -⟩ := finite_up hB h0 hR he₂.onto aboveT
  have : FiniteDimensional F' F₁' := .left F' F₁' M'
  have hker : ∀ (w : ValuationSubring M') (v : Place κ F'), w.comap (algebraMap F' M') = v.1 → ∀ σ ∈ stab F' w,
      AlgEquiv.restrictNormalHom F₁' σ = 1 → σ = 1 := fun w v hw σ hσ h2 =>
    eq_one_of_stab_eq_bot (hUM' w (isPlace_of_comap (F := F') (by rw [hcc, hw]; exact v.2)) (Set.notMem_empty _)) hσ ((hfix σ).1 h2)
  refine ⟨e, he, fun w hw => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := exists_ext (algebraMap L' M') w
    rw [hcc] at hw
    have h2 := hy (w.comap (algebraMap F₁' M')) (by rw [hcc, hw])
    rw [stab_comap hB] at h2 ⊢
    rw [(Subgroup.eq_bot_iff_forall (stab F' w)).2 fun σ hσ =>
      hker w y hw σ hσ ((Subgroup.eq_bot_iff_forall _).1 h2 _ ⟨σ, hσ, rfl⟩), Subgroup.map_bot]
  · obtain ⟨c, hc⟩ := exists_ext (algebraMap F M) η.1
    obtain ⟨c', hc', hle'⟩ := exists_specialisation_stabiliser_le hRR hB h0 h1 hR ht hs (by rw [IsScalarTower.algebraMap_apply F F₁ M]; exact hT) hE hc
    have h2 : Nat.card (stab F' c') ≤ finrank F L := by
      rw [← hd', ← IsGalois.card_aut_eq_finrank]
      exact Nat.card_le_card_of_injective ((AlgEquiv.restrictNormalHom F₁').comp (stab F' c').subtype)
        ((injective_iff_map_eq_one _).2 fun σ hσ => Subtype.ext (hker c' x hc' σ.1 σ.2 hσ))
    have h3 : (stab F c).map E.toMonoidHom = stab F' c' := Subgroup.eq_of_le_of_card_ge hle' (h2.trans (by
      rw [Subgroup.card_map_of_injective E.injective, ← hcard c hc]
      exact Nat.card_le_card_of_surjective _ (MonoidHom.subgroupMap_surjective _ _)))
    refine image_cusps hB e (c := c.comap (algebraMap L M)) (c' := c'.comap (algebraMap L' M')) (by rw [hcc, hc]) (by rw [hcc, hc']) ?_
    rw [stab_comap hB, stab_comap hB, ← h3, Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext σ b
    obtain ⟨a, ha⟩ := exists_sends onto b
    refine (algebraMap L' M').injective (Eq.trans ?_ (res_apply (E σ) b).symm)
    refine sends_unique (hj.2 _ _ (he.act _ _ _ ha)) ?_
    rw [res_apply]
    exact hE.act σ _ _ (hj.2 _ _ ha)

end OneBranchPointSpecialisation
open OneBranchPointSpecialisation

theorem r2 (hRR : RiemannRochStatement) (hHu : Hurwitz) (hB : Basics) (hBe : Bertini) (h0 : I0) (h1 : I1) (hR1 : R1) : R2 := by
  intro Ω κ F F' L _ _ _ _ _ _ _ _ _ _ _ _ ρ R t t' η x hfin hA hR ht hs hn hU
  let : Algebra Ω L := ((algebraMap F L).comp (algebraMap Ω F)).toAlgebra
  have : IsScalarTower Ω F L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨L', _, _, S, onto, above⟩ := exists_red hR.onto (algebraMap F L)
  let : Algebra κ L' := ((algebraMap F' L').comp (algebraMap κ F')).toAlgebra
  have : IsScalarTower κ F' L' := .of_algebraMap_eq fun _ => rfl
  have key := main_at hRR hHu hB hBe h0 h1 hR1 hA hR ht hs (by simpa using hn ⊤ inferInstance) hU onto above
  have := (hB.onePole κ F' ((i0_one h0 hR.toConst).curve 0).1).1
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨e, he, -, hc⟩ := key y hy.symm
  refine ⟨L', inferInstance, inferInstance, S, e, he, fun w hw hx => ?_, hc⟩
  obtain ⟨-, -, h, -⟩ := key ⟨_, hw⟩ fun h => hx (congrArg Subtype.val h).symm
  exact h w rfl

end SectionsAndComplements.FunctionField₂
