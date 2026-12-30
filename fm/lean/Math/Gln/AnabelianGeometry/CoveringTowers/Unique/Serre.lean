import Gln.AnabelianGeometry.CoveringTowers.Profinite.Frattini

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open scoped Pointwise commutatorElement

variable {H H' : Type*} [Group H] [Group H']

namespace Unique

def commutatorProducts : List H → Set H
  | [] => {1}
  | x :: l => Set.range (fun g : H => ⁅g, x⁆) * commutatorProducts l

theorem one_mem_commutatorProducts : ∀ l : List H, 1 ∈ commutatorProducts l
  | [] => rfl
  | x :: l => ⟨1, ⟨1, commutatorElement_one_left x⟩, 1, one_mem_commutatorProducts l, mul_one 1⟩

theorem commutatorProducts_subset : ∀ l : List H, commutatorProducts l ⊆ commutator H
  | [] => Set.singleton_subset_iff.2 (one_mem _)
  | x :: l => by
    rintro _ ⟨_, ⟨g, rfl⟩, s, hs, rfl⟩
    exact mul_mem (Subgroup.commutator_mem_commutator trivial trivial) (commutatorProducts_subset l hs)

theorem commutatorProducts_map {f : H →* H'} (hf : Function.Surjective f) :
    ∀ l : List H, commutatorProducts (l.map f) = f '' commutatorProducts l
  | [] => by simp [commutatorProducts]
  | x :: l => by
    rw [List.map_cons, commutatorProducts, commutatorProducts, Set.image_mul,
      commutatorProducts_map hf l, ← hf.range_comp, ← Set.range_comp]
    simp only [Function.comp_def, map_commutatorElement]

theorem isCompact_commutatorProducts [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] :
    ∀ l : List H, IsCompact (commutatorProducts l)
  | [] => isCompact_singleton
  | x :: l => (isCompact_range (by fun_prop : Continuous fun g => g * x * g⁻¹ * x⁻¹)).mul
    (isCompact_commutatorProducts l)

theorem mul_mem_commutatorProducts {l : List H} {z x s : H} (hx : x ∈ l)
    (hz : ∀ g, Commute g ⁅z, x⁆) (hs : s ∈ commutatorProducts l) :
    s * ⁅z, x⁆ ∈ commutatorProducts l := by
  induction hx generalizing s with
  | head l =>
    obtain ⟨_, ⟨g, rfl⟩, s, hs, rfl⟩ := hs
    refine ⟨_, ⟨g * z, rfl⟩, s, hs, ?_⟩
    beta_reduce
    rw [commutatorElement_mul_left_eq_conj_mul, (hz g).mul_inv_cancel, (hz _).eq, mul_assoc]
  | tail y _ ih =>
    obtain ⟨a, ha, s, hs, rfl⟩ := hs
    exact ⟨a, ha, _, ih hs, (mul_assoc ..).symm⟩

theorem exists_central_commutator [Group.IsNilpotent H] {S : Set H} (hS : Subgroup.closure S = ⊤)
    (h : commutator H ≠ ⊥) : ∃ z : H, ∃ x ∈ S, ⁅z, x⁆ ∈ Subgroup.center H ∧ ⁅z, x⁆ ≠ 1 := by
  contrapose! h
  rw [commutator_eq_bot_iff_center_eq_top, ← Subgroup.upperCentralSeries_one]
  refine Subgroup.upperCentralSeries.eq_top (b := 2) (by simp)
    (le_antisymm (Subgroup.upperCentralSeries_mono H one_le_two) fun z hz => ?_)
  rw [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one] at hz
  rw [Subgroup.upperCentralSeries_one, ← Subgroup.centralizer_univ, ← Subgroup.coe_top, ← hS,
    Subgroup.centralizer_closure]
  exact fun x hx => (commutatorElement_eq_one_iff_mul_comm.1 (h z x hx (hz x))).symm

theorem map_mem_commutator (f : H →* H') {a : H} (ha : a ∈ commutator H) : f a ∈ commutator H' :=
  map_derivedSeries_le_derivedSeries f 1 ⟨a, ha, rfl⟩

theorem closure_list_map (f : H →* H') (l : List H) :
    Subgroup.closure {x | x ∈ l.map f} = (Subgroup.closure {x | x ∈ l}).map f := by
  simp [MonoidHom.map_closure, Set.image]

theorem mem_commutatorProducts [Finite H] [Group.IsNilpotent H] {l : List H}
    (hl : Subgroup.closure {x | x ∈ l} = ⊤) {a : H} (ha : a ∈ commutator H) :
    a ∈ commutatorProducts l := by
  induction hn : Nat.card H using Nat.strong_induction_on generalizing H with | _ n ih
  by_cases h : commutator H = ⊥
  · obtain rfl : a = 1 := h.le ha
    exact one_mem_commutatorProducts l
  obtain ⟨z, x, hx, hz, hne⟩ := exists_central_commutator hl h
  let C := Subgroup.zpowers ⁅z, x⁆
  have : C.Normal := ⟨fun c hc g => by
    rwa [Subgroup.mem_center_iff.1 (Subgroup.zpowers_le.2 hz hc) g, mul_inv_cancel_right]⟩
  have hlt : Nat.card (H ⧸ C) < n := by
    rw [← hn, C.card_eq_card_quotient_mul_card_subgroup]
    exact lt_mul_right Nat.card_pos (C.one_lt_card_iff_ne_bot.2 (Subgroup.zpowers_ne_bot.2 hne))
  have hπ := QuotientGroup.mk'_surjective C
  obtain ⟨s, hs, e⟩ := (commutatorProducts_map hπ l).le <| ih _ hlt
    (by rw [closure_list_map, hl, Subgroup.map_top_of_surjective _ hπ])
    (map_mem_commutator (QuotientGroup.mk' C) ha) rfl
  obtain ⟨m, hm : _ ^ m = _⟩ := mem_powers_iff_mem_zpowers.2 (QuotientGroup.eq.1 e)
  rw [← mul_inv_cancel_left s a, ← hm]
  clear hm
  induction m with
  | zero => simpa using hs
  | succ m hm =>
    rw [pow_succ, ← mul_assoc]
    exact mul_mem_commutatorProducts hx (Subgroup.mem_center_iff.1 hz) hm

end Unique

open Tower.Unique

variable (p : ℕ) [Fact p.Prime] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H] [IsProP p H] [IsTopologicallyFG H]

include p

theorem IsProP.isClosed_commutator : IsClosed (commutator H : Set H) := by
  obtain ⟨S, hS, hd⟩ := IsTopologicallyFG.exists_finite (H := H)
  obtain ⟨l, rfl⟩ : ∃ l : List H, S = {x | x ∈ l} := ⟨hS.toFinset.toList, by simp⟩
  have hc := (isCompact_commutatorProducts l).isClosed
  refine (commutatorProducts_subset l).antisymm (fun a ha => ?_) ▸ hc
  by_contra hne
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hc.isOpen_compl.preimage (continuous_const_mul a)) (by simpa using hne)
  have hπ := QuotientGroup.mk'_surjective W.toSubgroup
  have := (isPGroup_quotient p W.toSubgroup W.isOpen).isNilpotent
  have hl : Subgroup.closure {x | x ∈ l.map (QuotientGroup.mk' W.toSubgroup)} = ⊤ := by
    rw [closure_list_map, ← Subgroup.coe_eq_univ, ← dense_discrete]
    exact hπ.denseRange.dense_image QuotientGroup.continuous_mk hd
  obtain ⟨s, hs, e⟩ := (commutatorProducts_map hπ l).le
    (mem_commutatorProducts hl (map_mem_commutator (QuotientGroup.mk' W.toSubgroup) ha))
  exact hW (QuotientGroup.eq.1 e.symm) (by simpa using hs)

theorem IsProP.proPFrattini_subset :
    (proPFrattini p (⊤ : Subgroup H) : Set H) ⊆ Set.range (fun x : H => x ^ p) * commutator H := by
  let V : Subgroup H := (powMonoidHom p).range.comap Abelianization.of
  have hV : (V : Set H) = Set.range (fun x : H => x ^ p) * commutator H := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro a ⟨⟨x⟩, hx⟩
      exact ⟨_, ⟨x, rfl⟩, _, (QuotientGroup.eq (a := x ^ p) (b := a)).1 hx, mul_inv_cancel_left ..⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, c, hc, rfl⟩
      exact ⟨Abelianization.of x, (QuotientGroup.mk_mul_of_mem (x ^ p) hc).symm⟩
  rw [← hV]
  refine (proPFrattini_le_iff ?_).2 ⟨fun x _ => ⟨Abelianization.of x, rfl⟩,
    (Abelianization.commutator_subset_ker _).trans (Subgroup.ker_le_comap _ _)⟩
  exact hV ▸ (isClosed_commutator p).mul_left_of_isCompact (isCompact_range (continuous_pow p))

variable [TopologicalSpace H'] [IsTopologicalGroup H']

theorem IsProP.isOpen_comap_proPFrattini (f : H →* H') {V : Subgroup H'} (hV : ∀ x, f x ∈ V) :
    IsOpen ((proPFrattini p V).comap f : Set H) := by
  refine Subgroup.isOpen_mono (H₁ := proPFrattini p ⊤) (fun a ha => ?_)
    ((isOpenIn_proPFrattini p (P := (⊤ : Subgroup H)) isClosed_univ).isOpen.preimage
      (continuous_id.subtype_mk Subgroup.mem_top))
  obtain ⟨_, ⟨x, rfl⟩, c, hc, rfl⟩ := proPFrattini_subset p ha
  refine mul_mem ?_ (Subgroup.commutator_le.2 (fun a _ b _ => ?_) hc)
  · rw [Subgroup.mem_comap, map_pow]
    exact pow_mem_proPFrattini (hV x)
  · rw [Subgroup.mem_comap, map_commutatorElement]
    exact commutator_le_proPFrattini V (Subgroup.commutator_mem_commutator (hV a) (hV b))

theorem IsProP.continuous_monoidHom [CompactSpace H'] [TotallyDisconnectedSpace H'] [IsProP p H']
    (f : H →* H') : Continuous f := by
  have key (n : ℕ) : IsOpen (((proPFrattini p)^[n] ⊤).comap f : Set H) := by
    induction n with
    | zero => exact isOpen_univ
    | succ n ih =>
      set U := ((proPFrattini p)^[n] ⊤).comap f
      have := Profinite.compactSpace_of_isClosed (U.isClosed_of_isOpen ih)
      have := IsTopologicallyFG.of_isOpen ih
      rw [Function.iterate_succ_apply']
      exact Subgroup.isOpen_mono (Subgroup.map_comap_le U.subtype _) (ih.isOpenMap_subtype_val _
        (isOpen_comap_proPFrattini p (f.comp U.subtype) fun x => x.2))
  refine continuous_of_continuousAt_one f (tendsto_nhds.2 fun s hs h1 => ?_)
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hs (map_one f ▸ h1)
  obtain ⟨n, hn⟩ := IsOpenIn.exists_iterate_proPFrattini_le p (U := W.toSubgroup) (P := ⊤)
    ⟨le_top, W.isOpen.preimage continuous_subtype_val⟩ isClosed_univ
  exact Filter.mem_of_superset ((key n).mem_nhds (Subgroup.one_mem _)) fun x hx => hW (hn hx)

end MainClauses.AnabelianReciprocity.Tower
