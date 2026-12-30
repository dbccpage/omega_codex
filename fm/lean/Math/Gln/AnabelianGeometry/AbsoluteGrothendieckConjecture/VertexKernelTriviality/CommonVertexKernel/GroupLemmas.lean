import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements

namespace AbsoluteGrothendieck.VertexKernelTriviality.CommonVertexKernel
open AbsoluteGrothendieck.VertexKernelTriviality

theorem exists_mem_zpowers_of_cyclic_isPGroup (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] [IsCyclic G] [Nontrivial G]
    (hG : IsPGroup p G) : ∃ x0 : G, x0 ≠ 1 ∧ ∀ s : G, s ≠ 1 → x0 ∈ Subgroup.zpowers s := by
  classical
  have hp : p.Prime := Fact.out
  have key : ∀ s : G, s ≠ 1 → ∃ t ∈ Subgroup.zpowers s, orderOf t = p := by
    intro s hs
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hG) s
    have h1 : p ∣ orderOf s := by
      rcases k with _ | k
      · exact absurd (orderOf_eq_one_iff.mp (by simpa using hk)) hs
      · rw [hk]; exact dvd_pow_self p (Nat.succ_ne_zero k)
    exact ⟨s ^ (orderOf s / p), Subgroup.npow_mem_zpowers s _,
      orderOf_pow_orderOf_div (orderOf_pos s).ne' h1⟩
  obtain ⟨s0, hs0⟩ := exists_ne (1 : G)
  obtain ⟨x0, -, hx0⟩ := key s0 hs0
  refine ⟨x0, fun h => hp.one_lt.ne' (by rw [← hx0, h, orderOf_one]), fun s hs => ?_⟩
  obtain ⟨t, hts, ht⟩ := key s hs
  have := Fintype.ofFinite G
  have hle := IsCyclic.card_pow_eq_one_le (α := G) hp.pos
  have hsub : (Finset.univ.filter (fun a : G => a ∈ Subgroup.zpowers t)) ⊆
      Finset.univ.filter (fun a : G => a ^ p = 1) := by
    intro a ha
    obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show (t ^ i) ^ p = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ht, pow_orderOf_eq_one, one_zpow]
  have hc : (Finset.univ.filter (fun a : G => a ∈ Subgroup.zpowers t)).card = p := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_zpowers, ht]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc]; exact hle)
  have hx : x0 ∈ Finset.univ.filter (fun a : G => a ∈ Subgroup.zpowers t) := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hx0, pow_orderOf_eq_one]⟩
  exact (Subgroup.zpowers_le.mpr hts) (Finset.mem_filter.mp hx).2

variable {F : Type} [Group F]

theorem conj_mem_of_mem_normaliser {B : Subgroup F} {h b : F} (hh : h ∈ SubgroupNormaliser B) (hb : b ∈ B) : h * b * h⁻¹ ∈ B :=
  (Subgroup.mem_normalizer_iff.mp hh b).mp hb

theorem inv_conj_mem_of_mem_normaliser {B : Subgroup F} {h b : F} (hh : h ∈ SubgroupNormaliser B) (hb : b ∈ B) : h⁻¹ * b * h ∈ B := by
  simpa using conj_mem_of_mem_normaliser ((SubgroupNormaliser B).inv_mem hh) hb

theorem pow_relIndex_mem_of_le {U N : Subgroup F} (hU : U ≤ N) (hN : N ≤ SubgroupNormaliser U) {k : F} (hk : k ∈ N) :
    k ^ U.relIndex N ∈ U := by
  have : (U.subgroupOf N).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hU).mpr hN
  exact Subgroup.pow_index_mem (U.subgroupOf N) ⟨k, hk⟩

theorem mem_of_pow_mem_of_coprime {U : Subgroup F} {k : F} {a b : ℕ} (hab : Nat.Coprime a b) (ha : k ^ a ∈ U) (hb : k ^ b ∈ U) :
    k ∈ U := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab] at h
  have e : k = (k ^ a) ^ (Nat.gcdA a b) * (k ^ b) ^ (Nat.gcdB a b) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← h]; simp
  rw [e]
  exact U.mul_mem (U.zpow_mem ha _) (U.zpow_mem hb _)

theorem exists_common_zpow_mod_subgroup (p : ℕ) [Fact p.Prime] {N N1 : Subgroup F} (h1 : N1 ≤ N) (hN : N ≤ SubgroupNormaliser N1) {a : ℕ}
    (ha : N1.relIndex N = p ^ a) (c : F) (hc : Subgroup.zpowers c ⊔ N1 = N) {s0 : F} (hs : s0 ∈ N)
    (hs1 : s0 ∉ N1) : ∃ x0 ∈ N, x0 ∉ N1 ∧ ∀ s ∈ N, s ∉ N1 → ∃ i : ℤ, ∃ u ∈ N1, x0 = s ^ i * u := by
  have : (N1.subgroupOf N).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer h1).mpr hN
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (N ⧸ N1.subgroupOf N) = p ^ a := ha
  have : Finite (N ⧸ N1.subgroupOf N) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have hcN : c ∈ N := hc ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers c)
  have hone : ∀ t : N, (QuotientGroup.mk t : N ⧸ N1.subgroupOf N) = 1 ↔ (t : F) ∈ N1 := fun t =>
    QuotientGroup.eq_one_iff t
  have : IsCyclic (N ⧸ N1.subgroupOf N) := by
    refine ⟨QuotientGroup.mk ⟨c, hcN⟩, fun q => ?_⟩
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
    have hle : Subgroup.zpowers c ⊔ N1 ≤ ((Subgroup.zpowers (QuotientGroup.mk ⟨c, hcN⟩ :
        N ⧸ N1.subgroupOf N)).comap (QuotientGroup.mk' _)).map N.subtype := by
      refine sup_le (Subgroup.zpowers_le.mpr ⟨⟨c, hcN⟩, Subgroup.mem_zpowers _, rfl⟩) fun u hu => ⟨⟨u, h1 hu⟩, ?_, rfl⟩
      show QuotientGroup.mk _ ∈ Subgroup.zpowers _
      rw [(hone ⟨u, h1 hu⟩).mpr hu]; exact Subgroup.one_mem _
    rw [hc] at hle
    obtain ⟨t', ht', e⟩ := hle t.2
    have : t' = t := Subtype.ext e
    subst this
    exact ht'
  have : Nontrivial (N ⧸ N1.subgroupOf N) := ⟨QuotientGroup.mk ⟨s0, hs⟩, 1, fun h => hs1 ((hone _).mp h)⟩
  obtain ⟨q, hq, hq2⟩ := exists_mem_zpowers_of_cyclic_isPGroup p _ (IsPGroup.of_card hcard)
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨t, t.2, fun h => hq ((hone t).mpr h), fun s hsN hs => ?_⟩
  obtain ⟨i, hi⟩ := hq2 (QuotientGroup.mk ⟨s, hsN⟩) (fun h => hs ((hone _).mp h))
  have hi' : (QuotientGroup.mk ((⟨s, hsN⟩ : N) ^ i) : N ⧸ N1.subgroupOf N) = QuotientGroup.mk t := by
    rw [QuotientGroup.mk_zpow]; exact hi
  have hm : (s ^ i)⁻¹ * (t : F) ∈ N1 := by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.mp hi'
  exact ⟨i, _, hm, by group⟩

theorem commutator_map_surjective_mod {L U : Subgroup F} [U.FiniteIndex] (hL : L ≤ SubgroupNormaliser U) {y : F} (hy : ∀ k ∈ L, y * k * y⁻¹ ∈ L)
    (hf : ∀ s ∈ L, y * s * y⁻¹ * s⁻¹ ∈ U → s ∈ U) {t : F} (ht : t ∈ L) :
    ∃ k ∈ L, (y * k * y⁻¹ * k⁻¹)⁻¹ * t ∈ U := by
  let f : L ⧸ U.subgroupOf L → L ⧸ U.subgroupOf L := fun q =>
    QuotientGroup.mk ⟨y * q.out * y⁻¹ * (q.out : F)⁻¹, L.mul_mem (hy _ q.out.2) (L.inv_mem q.out.2)⟩
  have hi : Function.Injective f := by
    intro q q' h
    have h2 : (y * q.out * y⁻¹ * (q.out : F)⁻¹)⁻¹ * (y * q'.out * y⁻¹ * (q'.out : F)⁻¹) ∈ U :=
      (QuotientGroup.eq (s := U.subgroupOf L)).mp h
    have h3 := inv_conj_mem_of_mem_normaliser (hL q.out.2) h2
    have h4 : (q.out : F)⁻¹ * q'.out ∈ U := by
      refine hf _ (L.mul_mem (L.inv_mem q.out.2) q'.out.2) ?_
      convert h3 using 1
      group
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact (QuotientGroup.eq (s := U.subgroupOf L)).mpr h4
  obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.mp hi) (QuotientGroup.mk ⟨t, ht⟩)
  exact ⟨q.out, q.out.2, (QuotientGroup.eq (s := U.subgroupOf L)).mp hq⟩

end AbsoluteGrothendieck.VertexKernelTriviality.CommonVertexKernel
