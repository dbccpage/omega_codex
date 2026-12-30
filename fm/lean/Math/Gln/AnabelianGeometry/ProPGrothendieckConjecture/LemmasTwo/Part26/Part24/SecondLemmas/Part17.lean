import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part22

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Subgroup
theorem exists_complement_of_coprime_relIndex_index {G : Type} [Group G] (B C : Subgroup G) [B.Normal] [C.Normal] (l : C ≤ B) (co : (C.relIndex B).Coprime B.index) :
    ∃ L, C ≤ L ∧ L ⊓ B ≤ C ∧ C.relIndex L = B.index ∧ ∀ k, ∃ y ∈ L, k⁻¹ * y ∈ B := by
  let f := QuotientGroup.mk' C
  have s : Function.Surjective f := QuotientGroup.mk'_surjective C
  have k : f.ker = C := QuotientGroup.ker_mk' C
  have := Normal.map ‹B.Normal› f s
  have i := B.index_map_eq s (k.trans_le l)
  obtain ⟨H, h⟩ := exists_right_complement'_of_coprime (N := B.map f) (by rwa [i, ← relIndex_ker, k])
  refine ⟨H.comap f, k.ge.trans (ker_le_comap _ _), fun x m => k.le (h.disjoint.le_bot ⟨⟨x, m.2, rfl⟩, m.1⟩), ?_, fun x => ?_⟩
  · refine (congrArg (relIndex · _) k).symm.trans ?_
    rw [← i, h.symm.index_eq_card, relIndex_ker, map_comap_eq_self_of_surjective s]
  · obtain ⟨⟨u, _, b, m, rfl⟩, e, -⟩ := h.symm.existsUnique (f x)
    exact ⟨x * b⁻¹, show f _ ∈ H by rw [map_mul, ← e, map_inv, mul_inv_cancel_right]; exact u.2, by simpa using m⟩
theorem auxiliaryVanishing_holds : ComplementsStatement := by
  intro p hp E _ A h n c
  have an : Antitone A := antitone_nat_of_succ_le fun j => (h j).2.1
  have st : ∀ j (K : {K // A j ≤ K ∧ (A j).relIndex K = (A 0).index}), ∃ L : {K // A (j + 1) ≤ K ∧ (A (j + 1)).relIndex K = (A 0).index}, L.1 ⊓ A j ≤ A (j + 1) ∧ ∀ k ∈ K.1, ∃ y ∈ L.1, k⁻¹ * y ∈ A j := by
    rintro j ⟨K, k1, k2⟩
    have := (h j).1
    have := (h (j + 1)).1
    obtain ⟨e, he⟩ := (h (j + 1)).2.2
    obtain ⟨L, l1, l2, l3, l4⟩ := exists_complement_of_coprime_relIndex_index ((A j).subgroupOf K) ((A (j + 1)).subgroupOf K) (comap_mono (h j).2.1) (by
      rw [relIndex_subgroupOf k1, ← relIndex, k2]
      exact ((hp.out.coprime_iff_not_dvd.2 n).pow_left e).coprime_dvd_left (he ▸ Dvd.intro _ (relIndex_mul_relIndex _ _ _ (h j).2.1 (an j.zero_le))))
    refine ⟨⟨L.map K.subtype, fun x m => ⟨⟨x, k1 ((h j).2.1 m)⟩, l1 m, rfl⟩, by rw [← relIndex_comap, ← k2]; exact l3⟩, ?_, fun k m => ?_⟩
    · rintro _ ⟨⟨x, m, rfl⟩, m'⟩
      exact l2 ⟨m, m'⟩
    · obtain ⟨y, a, b⟩ := l4 ⟨k, m⟩
      exact ⟨y, ⟨y, a, rfl⟩, b⟩
  choose F f1 f2 using st
  let K : ∀ j, {K // A j ≤ K ∧ (A j).relIndex K = (A 0).index} := Nat.rec ⟨⊤, le_top, relIndex_top_right _⟩ F
  refine ⟨⨅ j, (K j).1, .symm (isComplement'_of_disjoint_and_mul_eq_univ (disjoint_def.2 fun {x} a b => ?_) (Set.eq_univ_of_forall fun x => ?_))⟩
  · refine (c 1 fun j => by simp).unique (fun j => ?_) fun j => by simp
    rw [Pi.one_apply, inv_one, one_mul]
    exact j.rec b fun j o => f1 j (K j) ⟨mem_iInf.1 a (j + 1), o⟩
  · choose y y1 y2 using fun j (k : (K j).1) => f2 j (K j) k k.2
    let z : ∀ j, (K j).1 := Nat.rec ⟨x, trivial⟩ fun j k => ⟨y j k, y1 j k⟩
    obtain ⟨w, o, -⟩ := c (fun j => (z j).1) fun j => y2 j (z j)
    exact ⟨w, mem_iInf.2 fun j => by simpa using mul_mem (z j).2 ((K j).2.1 (o j)), _, inv_mem (o 0), show w * (x⁻¹ * w)⁻¹ = x by simp⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
