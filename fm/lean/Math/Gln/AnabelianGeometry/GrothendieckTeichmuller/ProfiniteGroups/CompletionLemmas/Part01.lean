import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas
section
variable {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]

private theorem cl_closed (S : Set P) : IsClosed (cl S : Set P) :=
  Subgroup.isClosed_topologicalClosure _

private theorem mem_cl {S : Set P} {s : P} (hs : s ∈ S) : s ∈ cl S :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hs)

private theorem cl_le {S T : Set P} (hs : ∀ s ∈ S, s ∈ cl T) : cl S ≤ cl T :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 hs) (cl_closed T)

private theorem deg (h : P1.All) (S : Set P) (a q : cl S) (hq : q.1 ∈ cl {a.1}) :
    ∃ m, q.1 = zp a.1 m ∧ ∀ d : cl S →ₜ* ProfiniteInt₃, d q = zp m (d a) := by
  have : CompactSpace (cl S) := isCompact_iff_compactSpace.1 (cl_closed S).isCompact
  have hq' : q.1 ∈ Set.range (zp a.1) := by
    rw [(h.zp P P a.1).2.2.2.2.2.2.2.1]; exact hq
  obtain ⟨m, hm⟩ := hq'
  refine ⟨m, hm.symm, fun d => ?_⟩
  have e : q = zp a m := Subtype.ext (hm.symm.trans
    ((h.zp (cl S) P a).2.2.1 ⟨(cl S).subtype, continuous_subtype_val⟩ m).1.symm)
  rw [e, ((h.zp (cl S) ProfiniteInt₃ a).2.2.1 d m).1, h.zh.2.1]

omit [TopologicalSpace P] [IsProfiniteGroup P] in
private theorem seg_mem (H : Subgroup P) (z : ℕ → P) (n : ℕ)
    (hz : ∀ j, 0 < j → j < n + 1 → z j ∈ H) : seg z 1 (n + 1) ∈ H := by
  refine H.list_prod_mem fun a ha => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range'_1] at hj
  exact hz j (by omega) (by omega)

private theorem mem_cl_singleton_of_commute_pow (hf : FreenessUniversalProperty₂) (h0 : MultiTwistFixedPointsDisc) (n : ℕ) (z : ℕ → P)
    (hz : Free fun i : Fin (n + 1) => z i) (p : P)
    (hp : p ∈ cl (Set.range fun i : Fin (n + 1) => z i)) (k : ℕ) (hk : 0 < k)
    (hc : Commute (z 0 ^ k) p) : p ∈ cl {z 0} := by
  obtain ⟨y, hy0, hy⟩ : ∃ y : ℕ → P, y 0 = z 0 * (seg z 1 (n + 1))⁻¹ ∧ ∀ j, 0 < j → y j = z j :=
    ⟨fun j => if j = 0 then z 0 * (seg z 1 (n + 1))⁻¹ else z j, if_pos rfl,
      fun j hj => if_neg hj.ne'⟩
  have hs : seg y 0 (n + 1) = z 0 := by
    have : seg y 0 (n + 1) = y 0 * seg z 1 (n + 1) := by
      simp only [seg, Nat.sub_zero, Nat.add_sub_cancel, List.range'_succ, List.map_cons,
        List.prod_cons]
      congr 2
      refine List.map_congr_left fun j hj => hy j ?_
      rw [List.mem_range'_1] at hj
      omega
    rw [this, hy0, inv_mul_cancel_right]
  have he : cl (Set.range fun i : Fin (n + 1) => y i) =
      cl (Set.range fun i : Fin (n + 1) => z i) := by
    have a1 : ∀ j, j < n + 1 → z j ∈ cl (Set.range fun i : Fin (n + 1) => z i) :=
      fun j hj => mem_cl ⟨⟨j, hj⟩, rfl⟩
    have a2 : ∀ j, j < n + 1 → y j ∈ cl (Set.range fun i : Fin (n + 1) => y i) :=
      fun j hj => mem_cl ⟨⟨j, hj⟩, rfl⟩
    apply le_antisymm <;> apply cl_le <;> rintro _ ⟨⟨j, hj⟩, rfl⟩ <;>
      rcases Nat.eq_zero_or_pos j with rfl | hj0
    · show y 0 ∈ _
      rw [hy0]
      exact mul_mem (a1 0 hj) (inv_mem (seg_mem _ z n fun j _ hj => a1 j hj))
    · show y j ∈ _
      rw [hy j hj0]; exact a1 j hj
    · show z 0 ∈ _
      rw [eq_mul_of_mul_inv_eq hy0.symm]
      exact mul_mem (a2 0 hj) (seg_mem _ z n fun j h1 hj => hy j h1 ▸ a2 j hj)
    · show z j ∈ _
      rw [← hy j hj0]; exact a2 j hj
  have hF := (hf P P _ _).2.2.2.2.1 inferInstance hz _ he
  refine h0 P (n + 1) y [(0, n + 1)] (fun _ => (z 0)⁻¹) _ k hF ⟨?_, ?_, ?_, ?_, ?_⟩
    (cl_closed _) hk ?_ p ?_ ?_
  · simp
  · simp
  · intro _ _ _ _; exact Commute.refl _
  · simp [hs]
  · intro A hA i hi hn
    rw [List.mem_singleton.1 hA] at hn
    exact absurd ⟨Nat.zero_le _, hi⟩ hn
  · intro i hi
    exact Or.inr ⟨_, List.mem_singleton.2 rfl, ⟨Nat.zero_le _, hi⟩, mem_cl hs⟩
  · rw [← he] at hp
    refine cl_le ?_ hp
    rintro _ ⟨j, rfl⟩
    exact mem_cl ⟨j, j.2, rfl⟩
  · simpa using hc

private theorem cen (hf : FreenessUniversalProperty₂) (h0 : MultiTwistFixedPointsDisc) {ι : Type} [Finite ι] (x : ι → P) (hx : Free x) (p : P)
    (hp : p ∈ cl (Set.range x)) (i : ι) (k : ℕ) (hk : 0 < k)
    (hc : Commute (x i ^ k) p) : p ∈ cl {x i} := by
  classical
  obtain ⟨n, ⟨e0⟩⟩ := Finite.exists_equiv_fin ι
  obtain _ | n := n
  · exact (e0 i).elim0
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) ≃ ι, e 0 = i :=
    ⟨(Equiv.swap 0 (e0 i)).trans e0.symm, by simp⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ → P, (fun j : Fin (n + 1) => z j) = x ∘ e :=
    ⟨fun j => if h : j < n + 1 then x (e ⟨j, h⟩) else 1, funext fun j => dif_pos j.2⟩
  have hz0 : z 0 = x i := he ▸ congrFun hz 0
  rw [← hz0] at hc ⊢
  refine mem_cl_singleton_of_commute_pow hf h0 n z ?_ p ?_ k hk hc
  · rw [hz]; exact (hf P P _ x).2.2.2.1 hx _ e.toEmbedding
  · rw [hz, e.surjective.range_comp]; exact hp
end

theorem basisElementCentraliserFacts_of_freeness (h : P1.All) (hf : FreenessUniversalProperty₂) (ha : AbelianisationByDegrees) (h0 : MultiTwistFixedPointsDisc) : BasisElementCentraliserFacts := by
  classical
  intro P ι _ _ _ _ x hx
  have hm : ∀ i, x i ∈ cl (Set.range x) := fun i => mem_cl ⟨i, rfl⟩
  have hd : ∀ i, ∃ d : cl (Set.range x) →ₜ* ProfiniteInt₃, d ⟨x i, hm i⟩ = zi 1 ∧
      ∀ j, i ≠ j → d ⟨x j, hm j⟩ = 1 := fun i => by
    obtain ⟨d, hd⟩ := (hf P ProfiniteInt₃ ι x).2.1 hx fun j => if i = j then zi 1 else 1
    exact ⟨d, by simp [hd], fun j hj => by simp [hd, hj]⟩
  have hcj : ∀ (d : cl (Set.range x) →ₜ* ProfiniteInt₃) p q, d (p * q * p⁻¹) = d q := fun d p q => by
    rw [map_mul, map_mul, map_inv, h.zh.1 (d p), mul_inv_cancel_right]
  have h1 : ∀ m : ProfiniteInt₃, zp m (zi 1) = m := fun m => by rw [h.zh.2.1, h.zh.2.2.1]
  have two : ∀ p ∈ cl (Set.range x), ∀ i j, i ≠ j → ∀ q ∈ cl {x i},
      p * q * p⁻¹ ∈ cl {x j} → q = 1 := by
    intro p hp i j hij q hq hpq
    obtain ⟨d, d1, d2⟩ := hd i
    have hq' : q ∈ cl (Set.range x) := cl_le (by rintro _ rfl; exact hm i) hq
    obtain ⟨m, e1, e2⟩ := deg h _ ⟨x i, hm i⟩ ⟨q, hq'⟩ hq
    obtain ⟨m', -, e3⟩ := deg h _ ⟨x j, hm j⟩ (⟨p, hp⟩ * ⟨q, hq'⟩ * ⟨p, hp⟩⁻¹) hpq
    have := e3 d
    rw [hcj, e2, d1, d2 j hij, h1, zp, map_one] at this
    rw [this, zp, map_one] at e1
    exact e1
  intro p hp
  refine ⟨fun i k hk hpk => cen hf h0 x hx p hp i k hk ?_, two p hp, fun hn U hU hc => ?_⟩
  · obtain ⟨d, d1, -⟩ := hd i
    obtain ⟨m, e1, e2⟩ := deg h _ ⟨x i, hm i⟩ (⟨p, hp⟩ * ⟨x i, hm i⟩ ^ k * ⟨p, hp⟩⁻¹) hpk
    obtain ⟨m', e3, e4⟩ := deg h _ ⟨x i, hm i⟩ (⟨x i, hm i⟩ ^ k)
      (show x i ^ k ∈ cl {x i} from pow_mem (mem_cl (Set.mem_singleton _)) k)
    have := e2 d
    rw [hcj, e4, d1, h1, h1] at this
    rw [← this, ← e3] at e1
    have e5 : p * x i ^ k * p⁻¹ = x i ^ k := e1
    exact (mul_inv_eq_iff_eq_mul.1 e5).symm
  · have hr := ((h.cl P P).2.2.2.2.2.1 U _ (cl_closed _) hU).2
    have key : ∀ i, p ∈ cl {x i} := fun i => by
      obtain ⟨k, hk, -, hku⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hr (hm i)
      exact cen hf h0 x hx p hp i k hk (hc _ hku.1).symm
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    exact two 1 (one_mem _) i j hij p (key i) (by simpa using key j)

end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
