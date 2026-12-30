import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part05
noncomputable section
open Filter Topology Set
namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem profinitePi_of_premises (hUBas : UBas) (hLEX : P1.CompletionLeftExact) : PiHat := fun X _ x => by
  obtain ⟨r, t, t0, h⟩ := (hUBas X).2.2 x
  refine ⟨hLEX _ _ _ Subtype.val_injective (Or.inr (Or.inl ⟨r, fun k => Subtype.ext ?_⟩)), ?_⟩
  · simpa [t0] using ((h x x k (mem_ui_iff_mem_ud.1 k.2)).1 (Joined.refl x)).2
  · rw [← image_univ, ← Hat.dense.closure_range, ← image_univ, hat_map_image_closure_of_image, P_eq_closure_image_discretePathClasses]
    congr 2; ext g; simp [mem_ui_iff_mem_ud]

theorem hat_map_comp_apply {A B C : Type} [Group A] [Group B] [Group C] (f : A →* B) (g : B →* C) (a : Hat A) :
    Hat.map (g.comp f) a = Hat.map g (Hat.map f a) :=
  congrFun (Hat.ext (f := Hat.map (g.comp f)) (g := fun a => Hat.map g (Hat.map f a)) (map_continuous _)
    (by fun_prop) fun x => by simp only [hat_map_of₂]; rfl) a

theorem kernelClosure_of_premises (hPiHat : PiHat) (_ : UBas) (hREX : P1.RightExactCompletion) (_ : P1.CompletionLeftExact) : KerCl := by
  intro X H _ _ k x
  refine ⟨fun y => by rw [P_eq_closure_image_discretePathClasses, hat_map_image_closure_of_image], fun hi => Subset.antisymm ?_ (closure_minimal ?_
    ((P.closed x x).inter (isClosed_eq (Hat.map k).continuous continuous_const)))⟩
  · rintro g ⟨hg, e⟩
    obtain ⟨u, rfl⟩ := (hPiHat X x).2.symm ▸ hg
    have h1 : Hat.map (k.subgroupMap (DiscreteFundamentalGroup x)) u = 1 := hi (by
      rw [map_one, ← hat_map_comp_apply, ← e, ← hat_map_comp_apply]; rfl)
    have h2 : u ∈ cl (Hat.of '' ((k.subgroupMap (DiscreteFundamentalGroup x)).ker : Set _)) :=
      (hREX _ _ _ (k.subgroupMap_surjective _)).2 ▸ h1
    rw [cl, ← Subgroup.coe_map, Subgroup.closure_eq] at h2
    have h3 := mem_image_of_mem (Hat.map (DiscreteFundamentalGroup x).subtype) (show u ∈ closure (Hat.of '' _) from h2)
    rw [hat_map_image_closure_of_image] at h3
    refine closure_mono (image_mono ?_) h3
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_ui_iff_mem_ud.1 v.2, congrArg Subtype.val hv⟩
  · rintro _ ⟨u, ⟨a, b⟩, rfl⟩
    exact ⟨of_mem_P_of_mem_discretePathClasses a, by rw [hat_map_of₂, b, map_one]⟩

theorem pathGroupExt_holds : PathFunctorExtendsToGroupHom := by
  intro X L _ _ _ _ _ _ S e hc hm
  classical
  have h0 : ∀ x, (∃ s ∈ S, Joined s x) → ∃ s ∈ S, ∃ t ∈ P s x, x ∈ S → s = x ∧ t = 1 := fun x ⟨s, hs, ⟨p⟩⟩ => by
    by_cases h : x ∈ S
    · exact ⟨x, h, 1, P.one x, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨s, hs, _, cls_mem p, fun k => (h k).elim⟩
  choose s hs t ht h1 using h0
  obtain ⟨k, hk⟩ := exists_hom_extending_partial_path_functor (H := L) (fun x => ∃ s ∈ S, Joined s x) (fun _ _ a ⟨s, b, c⟩ => ⟨s, b, c.trans a⟩)
    (fun x y a b p => e (s x a) (s y b) ((t y b)⁻¹ * cls p * t x a))
    (fun x y z a b c p q => by
      rw [← hm _ (hs x a) _ (hs y b) _ (hs z c) _ (P.mul (P.mul (P.inv (ht y b)) (cls_mem p)) (ht x a))
        _ (P.mul (P.mul (P.inv (ht z c)) (cls_mem q)) (ht y b)), cls_trans]
      congr 1; group)
    (fun _ _ _ _ _ _ H => by rw [cls_hom H])
  refine ⟨Hat.lift k, fun x hx y hy => EqOn.of_subset_closure (s := PathClassesBetween x y) ?_
    (Hat.lift k).continuous.continuousOn (hc x hx y hy) subset_closure subset_rfl⟩
  rintro _ ⟨p, rfl⟩
  have a : ∃ s ∈ S, Joined s x := ⟨x, hx, Joined.refl x⟩
  have b : ∃ s ∈ S, Joined s y := ⟨y, hy, Joined.refl y⟩
  rw [cls, Hat.lift_of, (hk x y p).1 a b, (h1 x a hx).1, (h1 x a hx).2, (h1 y b hy).1, (h1 y b hy).2]
  simp [cls]

theorem niceImplication_holds : NiceOf := fun X _ h => by
  have loc : ∀ (Y : Type) [TopologicalSpace Y] (p : Y → X), IsLocalHomeomorph p → HasSimplyConnectedBasis Y := by
    intro Y _ p hp y U hU
    obtain ⟨W, hW, e⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hp y
    have e' : IsOpenEmbedding ((interior W).restrict p) :=
      e.comp (IsOpenEmbedding.inclusion interior_subset (isOpen_interior.preimage continuous_subtype_val))
    have hy := mem_interior_iff_mem_nhds.2 hW
    obtain ⟨V, a, b, c, d⟩ := h (p y) _ (e'.isOpenMap.image_mem_nhds (x := ⟨y, hy⟩)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU))
    refine ⟨Subtype.val '' ((interior W).restrict p ⁻¹' V), ?_,
      isOpen_interior.isOpenMap_subtype_val _ (b.preimage e'.continuous), ⟨⟨y, hy⟩, c, rfl⟩, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨w', k, l⟩ := a hw
      exact e'.injective l ▸ k
    · refine IsEmbedding.subtypeVal.isSimplyConnected_image.2 (e'.isEmbedding.isSimplyConnected_image.1 ?_)
      rw [image_preimage_eq_of_subset (a.trans (image_subset_range _ _))]
      exact d
  refine ⟨⟨⟨fun x => ⟨fun U => ⟨fun hU => ?_, fun ⟨V, a, b⟩ => mem_of_superset a.1 b⟩⟩⟩, fun p => ?_⟩,
    fun W hW => loc W _ hW.isOpenEmbedding_subtypeVal.isLocalHomeomorph, loc⟩
  · obtain ⟨V, a, b, c, d⟩ := h x U hU
    exact ⟨V, ⟨b.mem_nhds c, IsSimplyConnected.isPathConnected d⟩, a⟩
  · obtain ⟨V, -, b, c, d⟩ := h p univ univ_mem
    refine ⟨V, b.mem_nhds c, fun x γ k => ?_⟩
    rw [← umap_sv_ucls γ k, discretePathClass_eq_of_simplyConnected _ (Path.refl _), discretePathClass_refl₄, map_one, map_one]

theorem separation_holds : Sep := fun X _ x y x' y' g h h' => by
  classical
  have key : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
      [TotallyDisconnectedSpace H] (e : G X →ₜ* H) (u : X → H),
      u y * e g * (u x)⁻¹ = u y' * e g * (u x')⁻¹ := fun H _ _ _ _ _ e u =>
    (gauge_P e u h).symm.trans (gauge_P e u h')
  letI : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  have k1 := fun z => key (Equiv.Perm (Fin 3)) 1 fun w => if w = z then finRotate 3 else 1
  by_cases e : x = x'
  · subst e
    refine Or.inl ⟨rfl, by_contra fun n => ?_⟩
    have := mul_right_cancel (mul_right_cancel (k1 y))
    rw [if_pos rfl, if_neg (Ne.symm n)] at this
    exact absurd this (by decide)
  have e1 : x = y := by
    by_contra n
    have := k1 x
    rw [if_pos rfl, if_neg (Ne.symm n), if_neg (Ne.symm e), show (1 : G X →ₜ* Equiv.Perm (Fin 3)) g = 1 from rfl] at this
    split_ifs at this <;> exact absurd this (by decide)
  have e2 : x' = y' := by
    by_contra n
    have := k1 x'
    rw [if_pos rfl, if_neg (Ne.symm n), if_neg e, show (1 : G X →ₜ* Equiv.Perm (Fin 3)) g = 1 from rfl] at this
    split_ifs at this <;> exact absurd this (by decide)
  subst e1 e2
  refine Or.inr ⟨rfl, rfl, by_contra fun n => ?_⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := g)) (Ne.symm n)
  let Q := G X ⧸ N.toSubgroup
  have : Finite Q := Subgroup.quotient_finite_of_isOpen _ N.isOpen'
  have : DiscreteTopology Q := QuotientGroup.discreteTopology N.isOpen'
  letI : TopologicalSpace (Equiv.Perm (Option Q)) := ⊥
  have : DiscreteTopology (Equiv.Perm (Option Q)) := ⟨rfl⟩
  let ρ := MulAction.toPermHom Q (Option Q)
  have := key (Equiv.Perm (Option Q)) ⟨ρ.comp (QuotientGroup.mk' _),
    (continuous_of_discreteTopology (f := ρ)).comp QuotientGroup.continuous_mk⟩
    fun w => if w = x then Equiv.swap none (some 1) else 1
  rw [if_pos rfl, if_neg (Ne.symm e), one_mul, inv_one, mul_one] at this
  have h2 : Equiv.swap none (some 1) (some ((g : Q) * 1)) = none := by
    have := congrArg (· none) this
    simp only [Equiv.Perm.mul_apply, Equiv.swap_inv, Equiv.swap_apply_left] at this
    exact this
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, mul_one] at h2
  exact hN ((QuotientGroup.eq_one_iff g).1 (Option.some.inj h2)) rfl

theorem product_statement_of_premises (_ : HomotopyStatement) (_ : UBas) (_ : PiHat) : ProductStatement := fun X Y _ _ v w => by
  let i : C(X, X × Y) := ⟨fun x => (x, v.2), by fun_prop⟩
  let j : C(Y, X × Y) := ⟨fun y => (w.1, y), by fun_prop⟩
  have h : ∀ p : Path v w, umap j (umap .snd (discretePathClass p)) * umap i (umap .fst (discretePathClass p)) = discretePathClass p := fun p => by
    have := discretePathClass_square_comm₂ (⟨fun z => ((p z.1).1, (p (z.1 * z.2)).2), by fun_prop⟩ : C(_, X × Y)) (Path.refl v) p
      ((p.map continuous_fst).map i.continuous) ((p.map continuous_snd).map j.continuous)
      fun s => by simp [i, j]
    rw [discretePathClass_refl₄, mul_one] at this
    simp only [discretePathMap_discretePathClass₂]; exact this
  have c1 : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) c, (∀ a, f a = c) →
      ∀ u, umap f u = 1 := fun f c hf u => DFunLike.congr_fun (monoidHom_ext_discretePathClass (f := umap f) (g := 1) fun _ _ p => by
    rw [discretePathMap_discretePathClass₂, discretePathClass_congr₃ _ (Path.refl c) fun s => hf _, discretePathClass_refl₄]; rfl) u
  have c2 : ∀ {A : Type} [TopologicalSpace A] (u : PathGroupoidUniversalGroup A), umap (.id A) u = u := fun u =>
    DFunLike.congr_fun (monoidHom_ext_discretePathClass (f := umap (.id _)) (g := .id _) fun _ _ p => by rw [discretePathMap_discretePathClass₂]; rfl) u
  have e1 : ContinuousMap.fst.comp i = .id _ := rfl
  have e2 : ContinuousMap.snd.comp j = .id _ := rfl
  refine ⟨InvOn.bijOn (f' := fun q => umap j q.2 * umap i q.1) ⟨?_, fun q _ => ?_⟩
    (fun g hg => ⟨umap_mem_ud .fst hg, umap_mem_ud .snd hg⟩) fun q hq => mul_mem_discretePathClasses₃ (umap_mem_ud j hq.2) (umap_mem_ud i hq.1),
    InvOn.bijOn (f' := fun q => profinitePathMap j q.2 * profinitePathMap i q.1) ⟨fun g hg => ?_, fun q _ => ?_⟩
    (fun g hg => ⟨P.map .fst hg, P.map .snd hg⟩) fun q hq => P.mul (P.map j hq.2) (P.map i hq.1)⟩
  · rintro _ ⟨p, rfl⟩; exact h p
  · simp only [map_mul, ← discretePathMap_comp₂, e1, e2, c2, c1 (ContinuousMap.fst.comp j) w.1 fun _ => rfl,
      c1 (ContinuousMap.snd.comp i) v.2 fun _ => rfl, one_mul, mul_one]
  · refine P.eqOn (f := fun g => profinitePathMap j (profinitePathMap .snd g) * profinitePathMap i (profinitePathMap .fst g)) (g := id)
      (by fun_prop) continuous_id (fun p => ?_) hg
    have := congrArg Hat.of (h p)
    simp only [map_mul, discretePathMap_discretePathClass₂] at this
    simp only [gmap_cls_eq_cls_map]; exact this
  · simp only [map_mul, ← profinitePathMap_comp, e1, e2, gmap_id_apply, gmap_eq_one_of_const (ContinuousMap.fst.comp j) w.1 fun _ => rfl,
      gmap_eq_one_of_const (ContinuousMap.snd.comp i) v.2 fun _ => rfl, one_mul, mul_one]

end PadicSections.GrothendieckTeichmullerTheory.T
