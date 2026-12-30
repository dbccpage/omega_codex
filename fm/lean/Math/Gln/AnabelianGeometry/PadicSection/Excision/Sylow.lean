import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open Subgroup MulAction

variable {p : ℕ} {G : Type} [Group G]

theorem exists_fixed_of_not_dvd_card {α : Type} [MulAction G α] (h : ¬ p ∣ Nat.card α)
    (hp : ∀ a : α, ∃ k, (stabilizer G a).index = p ^ k) : ∃ a : α, ∀ g : G, g • a = a := by
  have : Finite α := Nat.finite_of_card_ne_zero fun h0 => h (h0 ▸ dvd_zero p)
  have := Fintype.ofFinite (orbitRel.Quotient G α)
  contrapose! h
  rw [Nat.card_congr (selfEquivSigmaOrbits G α), Nat.card_sigma]
  refine Finset.dvd_sum fun o _ => ?_
  obtain ⟨k, hk⟩ := hp o.out
  rw [Nat.card_coe_set_eq, ← index_stabilizer, hk]
  refine dvd_pow_self p ?_
  rintro rfl
  obtain ⟨g, hg⟩ := h o.out
  exact hg ((eq_top_iff' _).1 (index_eq_one.1 hk) g)

variable [TopologicalSpace G]

variable (p) in
structure HasIndexPrimeTo (P D : Subgroup G) : Prop where
  le : P ≤ D
  isClosed : IsClosed (P : Set G)
  not_dvd : ∀ U : Subgroup G, IsOpen (U : Set G) → P ≤ U → ¬ p ∣ U.relIndex D

variable (p) in
def IsProGroup (P : Subgroup G) : Prop :=
  ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ k, U.relIndex P = p ^ k

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {P D U : Subgroup G}

theorem exists_normal_isOpen_le (hU : IsOpen (U : Set G)) :
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ N ≤ U := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU U.one_mem
  exact ⟨N.toSubgroup, inferInstance, N.isOpen, hN⟩

theorem IsProGroup.exists_pow_mem (hP : IsProGroup p P) (hU : IsOpen (U : Set G)) {g : G}
    (hg : g ∈ P) : ∃ k, g ^ p ^ k ∈ U := by
  obtain ⟨N, _, hN, hNU⟩ := exists_normal_isOpen_le hU
  obtain ⟨k, hk⟩ := hP N hN
  exact ⟨k, hNU (hk ▸ N.pow_relIndex_mem hg)⟩

variable [hp : Fact p.Prime]

theorem HasIndexPrimeTo.dvd_relIndex (hP : HasIndexPrimeTo p P D) (hU : IsOpen (U : Set G))
    (h : p ∣ U.relIndex D) : p ∣ U.relIndex P := by
  obtain ⟨N, _, hN, hNU⟩ := exists_normal_isOpen_le hU
  have hmap : ((P ⊔ N) ⊓ D).map (QuotientGroup.mk' N) = P.map (QuotientGroup.mk' N) :=
    le_antisymm (map_le_map_iff.2 (by simp)) (map_mono (le_inf le_sup_left hP.le))
  have e : U.relIndex ((P ⊔ N) ⊓ D) = U.relIndex P := by
    rw [← comap_map_eq_self (f := QuotientGroup.mk' N) (H := U) (by simpa using hNU),
      relIndex_comap, relIndex_comap, hmap]
  have := h.trans (relIndex_dvd_of_le_left D (inf_le_left : U ⊓ (P ⊔ N) ≤ U))
  rw [← relIndex_inf_mul_relIndex, e, hp.out.dvd_mul] at this
  exact this.resolve_right (hP.not_dvd _ (isOpen_mono le_sup_right hN) le_sup_left)

theorem HasIndexPrimeTo.inf (hP : HasIndexPrimeTo p P D) (hU : IsOpen (U : Set G))
    (h : ¬ p ∣ U.relIndex P) : HasIndexPrimeTo p (U ⊓ P) D :=
  ⟨inf_le_right.trans hP.le, (U.isClosed_of_isOpen hU).inter hP.isClosed, fun _ hV hle hd =>
    h (inf_relIndex_right U P ▸ (hP.dvd_relIndex hV hd).trans (relIndex_dvd_of_le_left P hle))⟩

variable (p) in
theorem exists_sylow (hD : IsClosed (D : Set G)) : ∃ P, HasIndexPrimeTo p P D ∧ IsProGroup p P := by
  have chain (c : Set (Subgroup G)) (hc : ∀ P ∈ c, HasIndexPrimeTo p P D) (hch : IsChain (· ≥ ·) c)
      (P : Subgroup G) (hP : P ∈ c) : HasIndexPrimeTo p (⨅ Q : c, Q.1) D := by
    have : Nonempty c := ⟨⟨P, hP⟩⟩
    have hcl (Q : c) : IsClosed (Q.1 : Set G) := (hc _ Q.2).isClosed
    refine ⟨iInf_le_of_le ⟨P, hP⟩ (hc P hP).le, by rw [coe_iInf]; exact isClosed_iInter hcl,
      fun U hU hle => ?_⟩
    intro hdvd
    obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun Q : c => (Q.1 : Set G) \ U)
      (fun Q R => (hch.directedOn.directed_val Q R).imp fun _ h =>
        ⟨fun _ hg => ⟨h.1 hg.1, hg.2⟩, fun _ hg => ⟨h.2 hg.1, hg.2⟩⟩)
      (fun Q => Set.not_subset.1 fun hQ => (hc _ Q.2).not_dvd U hU hQ hdvd)
      (fun Q => ((hcl Q).sdiff hU).isCompact) fun Q => (hcl Q).sdiff hU
    rw [Set.mem_iInter] at hg
    exact (hg ⟨P, hP⟩).2 (hle (mem_iInf.2 fun Q => (hg Q).1))
  obtain ⟨P, hP, hmin⟩ : ∃ P, Minimal (HasIndexPrimeTo p · D) P := by
    obtain ⟨P, -, hP⟩ := zorn_le_nonempty₀ (α := (Subgroup G)ᵒᵈ)
      {P | HasIndexPrimeTo p (OrderDual.ofDual P) D}
      (fun c hc hch P hP => ⟨_, chain c hc hch P hP, fun Q hQ =>
        iInf_le (α := Subgroup G) (fun Q : c => Q.1) ⟨Q, hQ⟩⟩) (OrderDual.toDual D)
      ⟨le_rfl, hD, fun U _ (h : D ≤ U) => by rw [relIndex_eq_one.2 h]; exact hp.out.not_dvd_one⟩
    exact ⟨P, hP⟩
  refine ⟨P, hP, fun U hU => ?_⟩
  obtain ⟨N, _, hN, hNU⟩ := exists_normal_isOpen_le hU
  have := N.quotient_finite_of_isOpen hN
  let π := QuotientGroup.mk' N
  obtain ⟨S⟩ : Nonempty (Sylow p (P.map π)) := inferInstance
  let V := (S.1.map (P.map π).subtype).comap π
  have hV : IsOpen (V : Set G) := isOpen_mono ((QuotientGroup.ker_mk' N).ge.trans (ker_le_comap _ _)) hN
  have hi : V.relIndex P = S.1.index := by
    rw [relIndex_comap, relIndex, subgroupOf, comap_map_eq_self_of_injective (subtype_injective _)]
  have hPV : P ≤ V := (hmin (hP.inf hV (hi ▸ S.not_dvd_index)) inf_le_right).trans inf_le_left
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 S.2
  have hd := relIndex_dvd_of_le_left P ((QuotientGroup.ker_mk' N).le.trans hNU)
  rw [relIndex_ker, ← S.1.card_mul_index, ← hi, relIndex_eq_one.2 hPV, mul_one, hk] at hd
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp.out).1 hd
  exact ⟨j, hj⟩

end MainClauses.AnabelianReciprocity.PadicSection.Excision
