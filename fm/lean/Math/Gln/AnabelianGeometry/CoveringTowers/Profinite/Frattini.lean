import Gln.AnabelianGeometry.CoveringTowers.Profinite.Derived
import Gln.AnabelianGeometry.CoveringTowers.Profinite.FinitelyGenerated

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

variable {p : ℕ}

section Finite

variable [Fact p.Prime] {Γ : Type*} [Group Γ] [Finite Γ] (hΓ : IsPGroup p Γ)
include hΓ

private theorem exists_le_index_eq (U : Subgroup Γ) {m : ℕ} (h : p ^ m ∣ U.index) :
    ∃ V, U ≤ V ∧ V.index = p ^ m := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := (hΓ.to_subgroup U).exists_card_eq
  obtain ⟨b, hb⟩ := hΓ.index U
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (hb ▸ h))
  have hcard : Nat.card Γ = p ^ (a + c) * p ^ m := by rw [← U.card_mul_index, ha, hb]; ring
  obtain ⟨V, hV, hle⟩ := Sylow.exists_subgroup_card_pow_prime_le p ⟨_, hcard⟩ U ha (by omega)
  rw [← V.card_mul_index, hV] at hcard
  exact ⟨V, hle, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hcard⟩

private theorem normal_of_index_eq {U : Subgroup Γ} (h : U.index = p) : U.Normal := by
  obtain ⟨a, ha⟩ := (hΓ.to_subgroup U).exists_card_eq
  refine Subgroup.normal_of_index_eq_minFac_card ?_
  rw [← U.card_mul_index, ha, h, ← pow_succ, (Fact.out : p.Prime).pow_minFac a.succ_ne_zero]

end Finite

variable {H H' : Type*} [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H']
  [IsTopologicalGroup H] {U V P : Subgroup H}

theorem isClosed_proPFrattini (U : Subgroup H) : IsClosed (proPFrattini p U : Set H) :=
  Subgroup.isClosed_topologicalClosure _

theorem pow_mem_proPFrattini {x : H} (hx : x ∈ U) : x ^ p ∈ proPFrattini p U :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨x, hx, rfl⟩))

theorem commutator_le_proPFrattini (U : Subgroup H) : ⁅U, U⁆ ≤ proPFrattini p U :=
  le_sup_right.trans (Subgroup.le_topologicalClosure _)

theorem derived_one_le_proPFrattini (U : Subgroup H) : derived U 1 ≤ proPFrattini p U :=
  Subgroup.topologicalClosure_minimal _ (commutator_le_proPFrattini U) (isClosed_proPFrattini U)

theorem proPFrattini_le_iff (hV : IsClosed (V : Set H)) :
    proPFrattini p U ≤ V ↔ (∀ x ∈ U, x ^ p ∈ V) ∧ ⁅U, U⁆ ≤ V :=
  ⟨fun h => ⟨fun _ hx => h (pow_mem_proPFrattini hx), (commutator_le_proPFrattini U).trans h⟩,
    fun h => Subgroup.topologicalClosure_minimal _
      (sup_le ((Subgroup.closure_le _).2 (Set.image_subset_iff.2 h.1)) h.2) hV⟩

theorem proPFrattini_le (hU : IsClosed (U : Set H)) : proPFrattini p U ≤ U :=
  (proPFrattini_le_iff hU).2 ⟨fun _ hx => U.pow_mem hx p, U.commutator_le_self⟩

theorem proPFrattini_mono : Monotone (proPFrattini p (H := H)) := fun _ V h =>
  (proPFrattini_le_iff (isClosed_proPFrattini V)).2 ⟨fun _ hx => pow_mem_proPFrattini (h hx),
    (Subgroup.commutator_mono h h).trans (commutator_le_proPFrattini V)⟩

theorem map_proPFrattini_le [IsTopologicalGroup H'] (f : H →ₜ* H') (U : Subgroup H) :
    (proPFrattini p U).map f.toMonoidHom ≤ proPFrattini p (U.map f.toMonoidHom) := by
  refine Subgroup.map_le_iff_le_comap.2 <|
    (proPFrattini_le_iff ((isClosed_proPFrattini _).preimage f.continuous)).2 ⟨fun x hx => ?_, ?_⟩
  · rw [Subgroup.mem_comap, map_pow]
    exact pow_mem_proPFrattini ⟨x, hx, rfl⟩
  · rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator]
    exact commutator_le_proPFrattini _

instance proPFrattini_normal (U : Subgroup H) [U.Normal] : (proPFrattini p U).Normal :=
  ⟨fun x hx e => proPFrattini_mono (a := U.map (Profinite.conjMap e).toMonoidHom) (b := U)
    (Subgroup.map_le_iff_le_comap.2 fun y hy => ‹U.Normal›.conj_mem y hy e)
    (map_proPFrattini_le (Profinite.conjMap e) U ⟨x, hx, rfl⟩)⟩

instance iterate_proPFrattini_normal (U : Subgroup H) [U.Normal] (n : ℕ) :
    ((proPFrattini p)^[n] U).Normal := by
  induction n with
  | zero => assumption
  | succ n _ => rw [Function.iterate_succ_apply']; infer_instance

theorem iterate_proPFrattini_antitone (hU : IsClosed (U : Set H)) :
    Antitone fun n => (proPFrattini p)^[n] U :=
  proPFrattini_mono.antitone_iterate_of_map_le (proPFrattini_le hU)

theorem derived_le_iterate_proPFrattini (U : Subgroup H) (n : ℕ) :
    derived U n ≤ (proPFrattini p)^[n] U := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (derived_one_le_proPFrattini (derived U n)).trans (proPFrattini_mono ih)

variable [CompactSpace H]

theorem map_proPFrattini [IsTopologicalGroup H'] [T2Space H'] (f : H →ₜ* H') (U : Subgroup H) :
    (proPFrattini p U).map f.toMonoidHom = proPFrattini p (U.map f.toMonoidHom) := by
  simp only [proPFrattini, Profinite.map_topologicalClosure, Subgroup.map_sup, Subgroup.map_commutator,
    MonoidHom.map_closure, Subgroup.coe_map, Set.image_image, map_pow]

variable (p) [Fact p.Prime]

omit [CompactSpace H] in
theorem isOpenIn_proPFrattini (hP : IsClosed (P : Set H)) [IsTopologicallyFG P] :
    IsOpenIn (proPFrattini p P) P := by
  let N := (proPFrattini p P).subgroupOf P
  have hc : commutator P ≤ N := Subgroup.commutator_le.2 fun x _ y _ =>
    commutator_le_proPFrattini P (Subgroup.commutator_mem_commutator x.2 y.2)
  have : N.Normal := .of_commutator_le _ hc
  have hN : IsClosed (N : Set P) := (isClosed_proPFrattini P).preimage continuous_subtype_val
  have : Finite (P ⧸ N) := IsTopologicallyFG.finite_of_isMulTorsion
    (Subgroup.Normal.quotient_commutative_iff_commutator_le.2 hc).is_comm.comm <|
    QuotientGroup.mk_surjective.forall.2 fun x => isOfFinOrder_iff_pow_eq_one.2
      ⟨p, (Fact.out : p.Prime).pos, (QuotientGroup.eq_one_iff (x ^ p)).2 (pow_mem_proPFrattini x.2)⟩
  have := N.finiteIndex_of_finite_quotient
  exact ⟨proPFrattini_le hP, N.isOpen_of_isClosed_of_finiteIndex hN⟩

theorem isOpenIn_iterate_proPFrattini (hP : IsClosed (P : Set H)) [IsTopologicallyFG P] (n : ℕ) :
    IsOpenIn ((proPFrattini p)^[n] P) P := by
  induction n with
  | zero => exact .refl P
  | succ n ih =>
    have := ih.isTopologicallyFG hP
    rw [Function.iterate_succ_apply']
    exact (isOpenIn_proPFrattini p (ih.isClosed hP)).trans ih

theorem IsProP.normal_of_index_eq [IsProP p H] (hU : IsOpen (U : Set H)) (hi : U.index = p) :
    U.Normal := by
  have hN := Profinite.isOpen_normalCore hU
  have := Profinite.finiteIndex_of_isOpen hN
  have hle := (QuotientGroup.ker_mk' U.normalCore).le.trans U.normalCore_le
  rw [← Subgroup.comap_map_eq_self hle]
  exact (Tower.normal_of_index_eq (isPGroup_quotient p _ hN)
    ((U.index_map_eq (QuotientGroup.mk'_surjective _) hle).trans hi)).comap _

theorem IsProP.exists_le_index_eq [IsProP p H] (hU : IsOpen (U : Set H)) {m : ℕ} (h : p ^ m ∣ U.index) :
    ∃ V, U ≤ V ∧ V.index = p ^ m := by
  have hN := Profinite.isOpen_normalCore hU
  have := Profinite.finiteIndex_of_isOpen hN
  have hπ := QuotientGroup.mk'_surjective U.normalCore
  rw [← U.index_map_eq hπ ((QuotientGroup.ker_mk' _).le.trans U.normalCore_le)] at h
  obtain ⟨V, hle, hV⟩ := Tower.exists_le_index_eq (isPGroup_quotient p _ hN) _ h
  exact ⟨_, Subgroup.map_le_iff_le_comap.1 hle, (V.index_comap_of_surjective hπ).trans hV⟩

namespace IsOpenIn

variable (h : IsOpenIn U P) (hP : IsClosed (P : Set H)) [IsProP p P]
include h hP

theorem le_normalizer_of_relIndex_eq (hi : U.relIndex P = p) : P ≤ .normalizer (U : Set H) :=
  have := Profinite.compactSpace_of_isClosed hP
  (Subgroup.normal_subgroupOf_iff_le_normalizer h.le).1 (IsProP.normal_of_index_eq p h.isOpen hi)

theorem proPFrattini_le_of_relIndex_eq (hi : U.relIndex P = p) : proPFrattini p P ≤ U := by
  have := Profinite.compactSpace_of_isClosed hP
  have := IsProP.normal_of_index_eq p h.isOpen hi
  have : IsCyclic (P ⧸ U.subgroupOf P) := isCyclic_of_prime_card hi
  have hc : commutator P ≤ U.subgroupOf P :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.1 inferInstance
  exact (proPFrattini_le_iff (h.isClosed hP)).2
    ⟨fun x hx => hi ▸ (U.subgroupOf P).pow_index_mem ⟨x, hx⟩,
      P.map_subtype_commutator ▸ Subgroup.map_le_iff_le_comap.2 hc⟩

theorem exists_le_relIndex_eq {m : ℕ} (hm : p ^ m ∣ U.relIndex P) :
    ∃ V, U ≤ V ∧ V ≤ P ∧ V.relIndex P = p ^ m := by
  have := Profinite.compactSpace_of_isClosed hP
  obtain ⟨V, hle, hV⟩ := IsProP.exists_le_index_eq p h.isOpen hm
  refine ⟨V.map P.subtype, fun x hx => ⟨⟨x, h.le hx⟩, hle hx, rfl⟩, Subgroup.map_subtype_le V, ?_⟩
  rwa [Subgroup.relIndex, Subgroup.subgroupOf, V.comap_map_eq_self_of_injective P.subtype_injective]

private theorem exists_relIndex_eq_succ (hne : U ≠ P) : ∃ n, U.relIndex P = p ^ (n + 1) := by
  obtain ⟨_ | n, hn⟩ := h.exists_relIndex_eq p hP
  exacts [(hne (h.le.antisymm (Subgroup.relIndex_eq_one.1 hn))).elim, ⟨n, hn⟩]

theorem exists_relIndex_eq_prime (hne : U ≠ P) : ∃ V, U ≤ V ∧ V ≤ P ∧ U.relIndex V = p := by
  obtain ⟨n, hn⟩ := exists_relIndex_eq_succ p h hP hne
  obtain ⟨V, hUV, hVP, hV⟩ := h.exists_le_relIndex_eq p hP (m := n) ⟨p, hn⟩
  rw [← U.relIndex_mul_relIndex V P hUV hVP, hV, pow_succ'] at hn
  exact ⟨V, hUV, hVP, Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos n) hn⟩

theorem exists_le_relIndex_eq_prime (hne : U ≠ P) : ∃ V, U ≤ V ∧ V ≤ P ∧ V.relIndex P = p := by
  obtain ⟨n, hn⟩ := exists_relIndex_eq_succ p h hP hne
  simpa using h.exists_le_relIndex_eq p hP (m := 1) (hn ▸ pow_dvd_pow p (by omega))

theorem exists_iterate_proPFrattini_le : ∃ n, (proPFrattini p)^[n] P ≤ U := by
  obtain ⟨n, hn⟩ := h.exists_relIndex_eq p hP
  use n
  induction n generalizing U with
  | zero => exact Subgroup.relIndex_eq_one.1 hn
  | succ n ih =>
    obtain ⟨V, hUV, hVP, hV⟩ := h.exists_le_relIndex_eq p hP (m := n) ⟨p, hn⟩
    rw [← U.relIndex_mul_relIndex V P hUV hVP, hV, pow_succ'] at hn
    have := IsProP.of_le p hVP
    have hV' : IsOpenIn V P := h.mono hUV hVP
    have hU : IsOpenIn U V := h.of_le hUV hVP
    rw [Function.iterate_succ_apply']
    exact (proPFrattini_mono (ih hV' hV)).trans <| hU.proPFrattini_le_of_relIndex_eq p (hV'.isClosed hP)
      (Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos n) hn)

end IsOpenIn

namespace IsProP

theorem exists_derived_le (hP : IsClosed (P : Set H)) [IsProP p P] (hU : IsOpen (U : Set H)) :
    ∃ n, derived P n ≤ U := by
  obtain ⟨n, hn⟩ := (IsOpenIn.of_isOpen hU P).exists_iterate_proPFrattini_le p hP
  exact ⟨n, (derived_le_iterate_proPFrattini P n).trans (hn.trans inf_le_left)⟩

variable [TotallyDisconnectedSpace H]

theorem iInf_derived (hP : IsClosed (P : Set H)) [IsProP p P] : ⨅ n, derived P n = ⊥ :=
  eq_bot_iff.2 fun _ hx => Profinite.eq_one_of_forall_mem fun N =>
    (exists_derived_le p hP N.isOpen).elim fun n hn => hn (Subgroup.mem_iInf.1 hx n)

variable [IsProP p H]

theorem eq_top_of_sup_proPFrattini (hU : IsClosed (U : Set H))
    (h : (U ⊔ proPFrattini p ⊤).topologicalClosure = ⊤) : U = ⊤ := by
  refine eq_top_iff.2 fun x _ => Profinite.mem_of_forall_mem_sup hU fun N => by_contra fun hx => ?_
  have hW : IsOpenIn (U ⊔ N.toSubgroup) ⊤ := isOpenIn_top_iff.2 (Subgroup.isOpen_mono le_sup_right N.isOpen)
  obtain ⟨V, hle, -, hi⟩ := hW.exists_le_relIndex_eq_prime p isClosed_univ fun e => hx (e ▸ trivial)
  have hV : IsOpenIn V ⊤ := hW.mono hle le_top
  refine (Fact.out : p.Prime).ne_one <| hi.symm.trans <| Subgroup.relIndex_eq_one.2 <| h.ge.trans ?_
  exact Subgroup.topologicalClosure_minimal _ (sup_le (le_sup_left.trans hle)
    (hV.proPFrattini_le_of_relIndex_eq p isClosed_univ hi)) (hV.isClosed isClosed_univ)

theorem topologicallyGenerates_of_image [T2Space H'] (π : H →ₜ* H')
    (hπ : π.toMonoidHom.ker ≤ proPFrattini p ⊤) {S : Set H} (h : TopologicallyGenerates (π '' S)) :
    TopologicallyGenerates S := by
  refine .of_forall_eq_top fun U hU hS => eq_top_of_sup_proPFrattini p hU <| eq_top_iff.2 fun x _ =>
    Subgroup.le_topologicalClosure _ (sup_le_sup_left hπ U ?_)
  rw [← Subgroup.comap_map_eq]
  exact h.mem (Profinite.isClosed_map π hU) (Set.image_mono hS) _

theorem surjective_of_surjective_mod_proPFrattini [CompactSpace H'] (f : H' →ₜ* H)
    (h : ∀ x, ∃ y, (f y)⁻¹ * x ∈ proPFrattini p ⊤) : Function.Surjective f := by
  refine f.toMonoidHom.range_eq_top.1 <| eq_top_of_sup_proPFrattini p
    (isCompact_range f.continuous).isClosed <| eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy⟩ := h x
  rw [← mul_inv_cancel_left (f y) x]
  exact Subgroup.le_topologicalClosure _ (Subgroup.mul_mem_sup ⟨y, rfl⟩ hy)

end IsProP

end MainClauses.AnabelianReciprocity.Tower
