import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ProfiniteLimits

noncomputable section
namespace ProPGrothendieck.MarkedLine

theorem finite_and_isPGroup_quotient_openNormal {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (h : ∀ U : OpenSubgroup G, ∃ e, U.toSubgroup.index = p ^ e)
    (N : OpenNormalSubgroup G) : Finite (G ⧸ N.toSubgroup) ∧ IsPGroup p (G ⧸ N.toSubgroup) := by
  obtain ⟨e, he⟩ := h N.toOpenSubgroup
  exact ⟨Nat.finite_of_card_ne_zero (he.trans_ne (pow_ne_zero e hp.out.ne_zero)), .of_card he⟩

theorem prod_ofFn_comp_eq_map_prod {G P : Type} [Group G] [Group P] (φ : G →* P) {n : ℕ} (ξ : Fin n → G) : (List.ofFn (φ ∘ ξ)).prod = φ (List.ofFn ξ).prod := by
  rw [map_list_prod, List.map_ofFn]

theorem marksGenerate_holds : MarksGenerate := by
  intro p _ Q _ _ _ _ _ _ n x ⟨_, h1, hM⟩ hQ
  have hd : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ := by
    refine top_unique fun q _ => mem_closure_iff.2 fun U hU hq => ?_
    obtain ⟨N, hN⟩ := exists_openNormalSubgroup_coset_subset hU hq
    obtain ⟨_, hP⟩ := finite_and_isPGroup_quotient_openNormal hQ N
    let φ := QuotientGroup.mk' N.toSubgroup
    let A := (Subgroup.closure (Set.range x)).map φ
    let ξ : Fin n → A := fun i => ⟨φ (x i), _, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
    have h2 : (List.ofFn (φ ∘ x)).prod = 1 := by rw [prod_ofFn_comp_eq_map_prod, h1, map_one]
    obtain ⟨t, ⟨ht, hx⟩, -⟩ := hM A (hP.to_subgroup A) ξ (Subtype.ext ((prod_ofFn_comp_eq_map_prod A.subtype ξ).symm.trans h2))
    have h3 : A.subtype.comp t = φ := (hM _ hP _ h2).unique ⟨ht.comp Subtype.val, funext fun i => congrArg Subtype.val (congrFun hx i)⟩ ⟨isLocallyConstant_mk_openNormalSubgroup N, rfl⟩
    obtain ⟨b, hb, hb'⟩ := (t q).2
    exact ⟨b, hN b ((DFunLike.congr_fun h3 q).symm.trans hb'.symm), hb⟩
  refine ⟨hd, fun G _ _ _ _ _ _ hG ξ hξ => ?_⟩
  have h (N : OpenNormalSubgroup G) : ∃! t : Q →* G ⧸ N.toSubgroup, IsLocallyConstant t ∧ t ∘ x = QuotientGroup.mk' _ ∘ ξ :=
    have := (finite_and_isPGroup_quotient_openNormal hG N).1
    hM _ (finite_and_isPGroup_quotient_openNormal hG N).2 _ (by rw [prod_ofFn_comp_eq_map_prod, hξ, map_one])
  choose t ht hu using h
  obtain ⟨F, hF, hFt⟩ := exists_continuous_lift_of_compatible_quotients (fun N => t N) (fun N => (ht N).1) fun N N' hle q g hg => by
    let ψ : G ⧸ N.toSubgroup →* G ⧸ N'.toSubgroup := QuotientGroup.map _ _ (.id G) hle
    rw [← hu N' (ψ.comp (t N)) ⟨(ht N).1.comp ψ, funext fun i => congrArg ψ (congrFun (ht N).2 i)⟩]
    exact congrArg ψ hg
  refine ⟨.mk' F fun a b => eq_of_forall_openNormalSubgroup_mk_eq fun N => by rw [QuotientGroup.mk_mul, hFt, hFt, hFt, map_mul],
    ⟨hF, funext fun i => eq_of_forall_openNormalSubgroup_mk_eq fun N => (hFt N _).trans (congrFun (ht N).2 i)⟩, fun s ⟨hs, hx⟩ => MonoidHom.ext fun q => eq_of_forall_openNormalSubgroup_mk_eq fun N => ?_⟩
  refine .trans ?_ (hFt N q).symm
  rw [← hu N ((QuotientGroup.mk' _).comp s) ⟨(isLocallyConstant_mk_openNormalSubgroup N).comp_continuous hs, hx ▸ rfl⟩]
  rfl
end ProPGrothendieck.MarkedLine
