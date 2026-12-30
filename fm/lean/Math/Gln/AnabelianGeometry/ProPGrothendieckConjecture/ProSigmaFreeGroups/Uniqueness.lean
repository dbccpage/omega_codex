import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)

section
variable {k Q F : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {r : ℕ}

theorem level_type_marked_places {T : BranchedGaloisCover k Q} (hT : Max T r) {V : Subgroup Q} (hV : IsOpen (V : Set Q)) :
    ∃ (n : ℕ) (S : Finset (Place k T.KK)), IsFunctionFieldOfGenus k (fx k T.af V) n ∧ S.Nonempty ∧ 2 * n + S.card ≤ rk V r + 1 ∧
      ∀ O d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → ∃ O0 ∈ S, ∃ v : V, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af v.1 O0 O := by
  classical
  obtain ⟨g0, S0, ⟨i1, i2, i3, e0⟩, hne, hb, hS0⟩ := hT
  have hfx := (ga_holds₂ k Q T).1
  have hj := fix_fixedField_top T
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨-, hdn, horb⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ Q T.KK T.af _ T.lin hj
  choose dn hdn using hdn
  obtain ⟨M', _, _, _, _, _, j', i, S', hj', hi, hS', hRH⟩ :=
    ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.riemannHurwitzOpenSubgroup_of_place_orbits ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ Q T.KK T.af _ V ⊥ (S0.image dn) T.lin hj hV inferInstance bot_le
      (fun f hf => T.inj (hf.trans (map_one _).symm)) (fun O W e hW f hf => by
        by_contra h1
        obtain ⟨O0, h0, g, hg⟩ := hS0 O f h1 hf
        refine hW (Finset.mem_image.2 ⟨O0, h0, Subtype.ext ?_⟩)
        rw [← hdn O0, ← e]
        exact (horb _ _).2 ⟨g, hg⟩)
  have hlin : ProfiniteSurfaceGroupLocal.Lin k (T.af.comp V.subtype) :=
    ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩
  obtain ⟨hup', hdn', horb'⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k M' V T.KK _ j' hlin hj'
  choose up' hup' using hup'
  have hr : j'.fieldRange = fx k T.af V := by
    ext z
    rw [hfx, AlgHom.mem_fieldRange, ← hj' z]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d d.2⟩
  let E : M' ≃ₐ[k] fx k T.af V := (AlgEquiv.ofInjectiveField j').trans (IntermediateField.equivOfEq hr)
  have key : ∀ O0 ∈ S0, ∀ O g, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af g O0 O → ∃ O1 ∈ S'.image up', ∃ v : V, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af v.1 O1 O := fun O0 h0 O g hg => by
    obtain ⟨W', hW'⟩ := hdn' O
    refine ⟨up' W', Finset.mem_image_of_mem _ ((hS' W').2 ⟨dn O0, Finset.mem_image_of_mem _ h0, ?_⟩),
      (horb' _ _).1 ((hup' W').trans hW'.symm)⟩
    rw [← hdn O0, (horb _ _).2 ⟨g, hg⟩, ← hW']
    ext m
    simp only [ValuationSubring.mem_comap, RingHom.coe_coe, hi]
  refine ⟨FunctionFieldAdelesRiemannRoch.gen k M', S'.image up',
    ((gn_holds₂ k M' _ _ ⟨_, inferInstance, inferInstance, rfl⟩).1 (RingEquiv.refl k) E.toRingEquiv
      (fun c => E.commutes c) _).2 rfl, ?_, ?_, fun O d hd hm => ?_⟩
  · obtain ⟨O, hO⟩ := hne
    obtain ⟨O1, h, -⟩ := key O hO O 1 fun z => by rw [map_one]; rfl
    exact ⟨O1, h⟩
  · have hRH' : 2 * (FunctionFieldAdelesRiemannRoch.gen k M' : ℤ) - 2 + S'.card = V.index * (2 * (g0 : ℤ) - 2 + (S0.image dn).card) := by
      rw [← e0]
      exact hRH
    have h1 : (S'.image up').card ≤ S'.card := Finset.card_image_le
    have h2 : (S0.image dn).card ≤ S0.card := Finset.card_image_le
    have h3 : (V.index : ℤ) * (2 * (g0 : ℤ) - 2 + (S0.image dn).card) ≤ V.index * (r - 1 : ℕ) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    rw [← hRH', ← Nat.cast_mul] at h3
    simp only [rk]
    omega
  · obtain ⟨O0, h0, g, hg⟩ := hS0 O d hd hm
    exact key O0 h0 O g hg

omit [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] in
theorem max_of_level_quotient {S : BranchedGaloisCover k Q} (hS : Max S r) {V : Subgroup Q} {q : V →* F} (hV : IsOpen (V : Set Q))
    (hc : Continuous q) (hs : Function.Surjective q) {S1 : BranchedGaloisCover k F} {j : S1.KK →ₐ[k] S.KK} (h : Quo S V q S1 j) :
    Max S1 (rk V r) := by
  classical
  obtain ⟨n, A, hn, hA, hb, hm⟩ := level_type_marked_places hS hV
  obtain ⟨h1, h2, -⟩ := quo_orb h.2 hV hc
  choose tr htr using h2
  refine ⟨n, A.image tr, genus_fixedField_top_of_genus_fixedField hs h.1 h.2 (inF.gn k) hn, hA.image _,
    le_trans (Nat.add_le_add_left Finset.card_image_le _) hb, fun P d hd hP => ?_⟩
  obtain ⟨v, rfl⟩ := hs d
  obtain ⟨O, hO⟩ := h1 P
  obtain ⟨w, hw, hwm⟩ := quo_up h.1 h.2 hV hc hO hO hP
  obtain ⟨O0, h0, u, hu⟩ := hm O w.1 (fun e => hd (by rw [← hw, show w = 1 from Subtype.ext e, map_one])) hwm
  exact ⟨tr O0, Finset.mem_image_of_mem _ h0, q u, quo_dn h.1 (htr O0) hO hu⟩

theorem free_sol_comap_level_quotient {T : BranchedGaloisCover k Q} {K1 : IntermediateField k T.KK} (hK : Sol T r K1) {V : Subgroup Q} {q : V →* F}
    (hV : IsOpen (V : Set Q)) (hc : Continuous q) (hs : Function.Surjective q) {T1 : BranchedGaloisCover k F} {i : T1.KK →ₐ[k] T.KK}
    (h : Quo T V q T1 i) : Sol T1 (rk V r) (K1.comap i) := by
  obtain ⟨S, θ, hS, hθ, rfl⟩ := hK
  obtain ⟨S1, j, hj⟩ := allQuotientTowerExists_holds k F Q S V q hV hc hs
  obtain ⟨ψ, hψ⟩ := exists_algHom_lift_of_forall_mem_range i (θ.comp j) fun z => (h.2 _).2 fun v hv =>
    (hθ v.1 (j z)).symm.trans (congrArg θ ((hj.2 _).1 ⟨z, rfl⟩ v hv))
  have hψ' : ∀ z, i (ψ z) = θ (j z) := hψ
  refine ⟨S1, ψ, max_of_level_quotient hS hV hc hs hj, fun d z => i.toRingHom.injective ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := hs d
    show i _ = i _
    rw [h.1, hψ', hψ', hj.1]
    exact hθ _ _
  · ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨j w, (hψ' w).symm⟩
    · rintro ⟨y, hy⟩
      have hy' : θ y = i z := hy
      obtain ⟨w, rfl⟩ := (hj.2 y).2 fun v hv => θ.toRingHom.injective (by
        show θ _ = θ _
        rw [hθ, hy']
        exact (h.2 _).1 ⟨z, rfl⟩ v hv)
      exact ⟨w, i.toRingHom.injective ((hψ' w).trans hy')⟩
end

example (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (r : ℕ) :
    (∀ (_ : k →+* Qb p) (a : Fin r → Q) (T A B : BranchedGaloisCover k Q) (α : A.KK →ₐ[k] T.KK) (β : B.KK →ₐ[k] T.KK), p ∈ P \ {2} → FeS P a →
      (∀ (U : OpenNormalSubgroup Q), ∀ q ∉ P, q.Prime → ¬ q ∣ U.toSubgroup.index) → Max A r → Max B r →
      (∀ d x, T.af d (α x) = α (A.af d x)) → (∀ d y, T.af d (β y) = β (B.af d y)) → ∀ x, ∃ y, β y = α x) ↔ ProSigmaFreeGroups.ProSigmaFreeSolutionUnique p P k Q r := by
  constructor
  · rintro h ⟨h2, hp, ⟨a, ha⟩, hU⟩ ⟨ι⟩ T _ _ ⟨A, α, hA, hα, rfl⟩ ⟨B, β, hB, hβ, rfl⟩
    have u : ∀ (U : OpenNormalSubgroup Q), ∀ q ∉ P, q.Prime → ¬ q ∣ U.toSubgroup.index := fun U q n x y => n (hU U q x y)
    apply le_antisymm <;> rintro _ ⟨x, rfl⟩
    · exact h ι a T A B α β ⟨hp, h2⟩ ha u hA hB (fun d x => (hα d x).symm) (fun d x => (hβ d x).symm) x
    · exact h ι a T B A β α ⟨hp, h2⟩ ha u hB hA (fun d x => (hβ d x).symm) (fun d x => (hα d x).symm) x
  · intro h ι a T A B α β hp ha u hA hB hα hβ x
    exact (h ⟨hp.2, hp.1, ⟨a, ha⟩, fun U q x y => by_contra fun n => u U q n x y⟩ ⟨ι⟩ T _ _
      ⟨A, α, hA, fun d x => (hα d x).symm, rfl⟩ ⟨B, β, hB, fun d x => (hβ d x).symm, rfl⟩).le ⟨x, rfl⟩

theorem aUNQ_of_aLV_free (lv : aLV) : ProSigmaFreeGroups.allProSigmaFreeSolutionUnique := by
  intro p _ P k _ _ _ Q _ _ _ _ _ _ r hS hι T K1 K2 h1 h2
  ext z
  obtain ⟨V, hz⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (T.lin.2 z)
    (show T.af 1 z = z by rw [map_one]; rfl)
  have hV : IsOpen (V.toSubgroup : Set Q) := V.isOpen
  obtain ⟨F, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q V.toSubgroup hV).1
  obtain ⟨T1, i, h⟩ := allQuotientTowerExists_holds k F Q T V.toSubgroup q hV hq.1 hq.2.1
  have e := aUNQ_holds_free p k F _ (lv p P Q F r hS V.toSubgroup q hV inferInstance hq).1 hι T1 _ _
    (free_sol_comap_level_quotient h1 hV hq.1 hq.2.1 h) (free_sol_comap_level_quotient h2 hV hq.1 hq.2.1 h)
  obtain ⟨w, rfl⟩ := (h.2 z).2 fun v _ => hz v.2
  exact SetLike.ext_iff.1 e w

end ProPGrothendieck.ProSigmaFreeGroups
