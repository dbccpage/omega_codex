import Gln.ForMathlib.Combinatorics.SurfaceMap.Basic

open Finset

namespace PlaneNet

variable {E V G : Type} [Group G] {M rest : V → List (Dart E)} {ent : V → Dart E} {K : Finset V}
  {l w : List (Dart E)}

variable (rest ent) in
inductive IsTour : Finset V → List (Dart E) → List (Dart E) → Prop
  | nil : IsTour ∅ [] []
  | pass {K : Finset V} {d : Dart E} {l w : List (Dart E)} :
      d.flip ∉ Set.range ent → IsTour K l w → IsTour K (d :: l) (d :: w)
  | enter {K : Finset V} {v : V} {l w : List (Dart E)} (h : v ∉ K) :
      IsTour K (rest v ++ ent v :: l) w → IsTour (cons v K h) ((ent v).flip :: l)
        ((ent v).flip :: w)

variable (M rest ent) in
structure IsEntryForest : Prop where
  isRotated (v) : M v ~r rest v ++ [ent v]
  exists_rank : ∃ rank : V → ℕ, ∀ u v, (ent v).flip ∈ M u → rank u < rank v
  notMem (u v) : ent v ∉ rest u

theorem exists_rank_rotate [Fintype V] {P : Dart E → Prop}
    (entry : ∀ S : Set V, S.Nonempty → ∃ v ∈ S, ∃ d ∈ M v, P d ∧ ∀ u ∈ S, d.flip ∉ M u) :
    ∃ rank : List (Dart E) → ℕ, ∀ l ∈ Set.range M, ∃ k x d, l.rotate k = x ++ [d] ∧ P d ∧
      ∀ u, d.flip ∈ M u → rank (M u) < rank l := by
  classical
  suffices ∀ S : Finset (List _), ∃ rank : List _ → ℕ, ∀ v, M v ∈ S → ∃ k x d,
      (M v).rotate k = x ++ [d] ∧ P d ∧ ∀ u, M u ∈ S → d.flip ∈ M u → rank (M u) < rank (M v) by
    simpa using this (univ.image M)
  intro S
  induction S using Finset.eraseInduction with | _ S ih
  obtain empty | ne := {v | M v ∈ S}.eq_empty_or_nonempty
  · exact ⟨0, fun v hv => (empty.le hv).elim⟩
  obtain ⟨v, hv, d, mem, holds, alone⟩ := entry _ ne
  obtain ⟨rank, lower⟩ := ih (M v) hv
  refine ⟨fun l => if l = M v then 0 else rank l + 1, fun u hu => ?_⟩
  by_cases same : M u = M v
  · obtain ⟨X, Y, eq⟩ := List.append_of_mem mem
    refine ⟨(X ++ [d]).length, Y ++ X, d, ?_, by grind⟩
    simpa [same, eq] using List.rotate_append_length_eq (X ++ [d]) Y
  · obtain ⟨k, x, d, h⟩ := lower u (mem_erase.2 ⟨same, hu⟩)
    exact ⟨k, x, d, by grind⟩

theorem IsEntryForest.of_nodup [Fintype V] (once : (dartsOf M).Nodup)
    (rotated : ∀ v, M v ~r rest v ++ [ent v]) (rank : V → ℕ)
    (lower : ∀ u v, (ent v).flip ∈ M u → rank u < rank v) : IsEntryForest M rest ent where
  isRotated := rotated
  exists_rank := ⟨rank, lower⟩
  notMem u v mem := by
    obtain ⟨nodup, apart⟩ := nodup_dartsOf.1 once
    obtain rfl : u = v :=
      apart u v (ent v) (by simp [(rotated u).mem_iff, mem]) (by simp [(rotated v).mem_iff])
    grind [(rotated u).nodup_iff.1 (nodup u)]

theorem IsTour.prefix {d} (h : IsTour rest ent K (l ++ [d]) w)
    (off : ∀ a ∈ l, a.flip ∉ Set.range ent) : l ++ [d] <+: w := by
  induction l generalizing w <;> cases h <;>
    simp_all [Dart.flip_flip, -Set.mem_range, Set.mem_range_self]

theorem IsTour.subset_and_sublist (h : IsTour rest ent K l w) :
    l ⊆ w ∧ ∀ v ∈ K, [(ent v).flip, ent v].Sublist w := by
  induction h <;> grind

variable (forest : IsEntryForest M rest ent)
include forest

theorem IsEntryForest.mem_iff {d v} : d ∈ M v ↔ d ∈ rest v ∨ d = ent v := by
  simp [(forest.isRotated v).mem_iff]

theorem IsTour.coe_eq (h : IsTour rest ent K l w) :
    Multiset.ofList w = .ofList l + ∑ v ∈ K, .ofList (M v) := by
  induction h with
  | nil => simp
  | pass _ _ ih => simp [← Multiset.cons_coe, ih]
  | @enter _ v _ _ _ _ ih =>
    simp only [sum_cons, ih, Multiset.coe_eq_coe.2 (forest.isRotated v).perm,
      ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil]
    abel

theorem IsEntryForest.flip_ne (u v) : (ent v).flip ≠ ent u := fun eq => by
  obtain ⟨rank, lower⟩ := forest.exists_rank
  exact (lower u v (by simp [eq, forest.mem_iff])).not_gt
    (lower v u (by simp [← eq, Dart.flip_flip, forest.mem_iff]))

theorem IsEntryForest.exists_isTour [DecidableEq E]
    (pair : ∀ v, l.count (ent v).flip + ∑ u ∈ K, (M u).count (ent v).flip =
      ∑ u ∈ K, (M u).count (ent v)) : ∃ w, IsTour rest ent K l w := by
  classical
  induction K using Finset.strongInduction generalizing l with | _ K fewer
  induction l with
  | nil =>
    obtain rfl | ne := K.eq_empty_or_nonempty
    · exact ⟨_, .nil⟩
    obtain ⟨rank, lower⟩ := forest.exists_rank
    obtain ⟨v, hv, least⟩ := K.exists_min_image rank ne
    have absent : ∑ u ∈ K, (M u).count (ent v).flip = 0 := sum_eq_zero fun u hu =>
      List.count_eq_zero.2 fun mem => (lower u v mem).not_ge (least u hu)
    have present : 0 < ∑ u ∈ K, (M u).count (ent v) :=
      sum_pos_iff.2 ⟨v, hv, by simp [forest.mem_iff]⟩
    rw [← pair v, absent] at present
    simp at present
  | cons d l shorter =>
    by_cases h : d.flip ∈ Set.range ent
    ·
      obtain ⟨u, hu⟩ := h
      obtain ⟨v, hv, mem⟩ : ∃ v ∈ K, ent u ∈ M v := by
        have present : 0 < ∑ v ∈ K, (M v).count (ent u) := by
          rw [← pair u]
          simp [hu, d.flip_flip]
        simpa [sum_pos_iff] using present
      have same : ent u = ent v := (forest.mem_iff.1 mem).resolve_left (forest.notMem v u)
      obtain rfl : d = (ent v).flip := by rw [← same, hu, d.flip_flip]
      obtain ⟨K, new, rfl⟩ : ∃ K' h, K = cons v K' h := ⟨K.erase v, by simp, by simp [hv]⟩
      have pair' (u) : (rest v ++ ent v :: l).count (ent u).flip +
          ∑ x ∈ K, (M x).count (ent u).flip = ∑ x ∈ K, (M x).count (ent u) := by
        have moved : (rest v ++ ent v :: l).count (ent u).flip =
            (M v).count (ent u).flip + l.count (ent u).flip := by
          rw [(forest.isRotated v).perm.count_eq, ← List.count_append, ← List.append_cons]
        have lost : ((ent v).flip :: l).count (ent u).flip =
            l.count (ent u).flip + (M v).count (ent u) := by
          simp [(forest.isRotated v).perm.count_eq, List.count_eq_zero.2 (forest.notMem v u),
            List.count_cons, Dart.flip, Prod.ext_iff]
        have before := pair u
        rw [sum_cons, sum_cons] at before
        linarith [before, moved, lost]
      obtain ⟨w, tour⟩ : ∃ w, IsTour rest ent K (rest v ++ ent v :: l) w :=
        fewer K (ssubset_cons new) pair'
      exact ⟨(ent v).flip :: w, tour.enter new⟩
    ·
      have ne (v) : d ≠ (ent v).flip := fun eq => h ⟨v, by rw [eq, Dart.flip_flip]⟩
      obtain ⟨w, tour⟩ : ∃ w, IsTour rest ent K l w :=
        shorter fun v => by rw [← pair v, List.count_cons_of_ne (ne v)]
      exact ⟨d :: w, tour.pass h⟩

section
variable {θ ψ : E → G} (kill : ∀ v, ψ (ent v).1 = 1) (same : ∀ a, (∀ v, a ≠ (ent v).1) → θ a = ψ a)
include kill same

open Classical in
theorem IsTour.conjClass_le (h : IsTour rest ent K l w) (g : G) :
    conjClass (g * wordValue ψ w) ≤ conjClass (g * wordValue θ (l.filter (· ∉ Set.range ent))) *
      ∏ v ∈ K, conjClass (wordValue θ (M v)) := by
  induction h generalizing g with
  | nil => simp
  | @pass K d l w h _ ih =>
    grw [wordValue_cons, ← mul_assoc, ih]
    by_cases entry : d ∈ Set.range ent
    · obtain ⟨v, rfl⟩ := entry
      simp [kill]
    · have off : θ d.1 = ψ d.1 := same _ fun v eq => by grind [Dart.eq_or_eq_flip eq.symm]
      rw [List.filter_cons_of_pos (by simpa using entry), wordValue_cons, mul_assoc g, off]
  | @enter K v l w h _ ih =>
    have kept : (rest v).filter (· ∉ Set.range ent) = rest v :=
      List.filter_eq_self.2 (by grind [forest.notMem])
    let l' := l.filter (· ∉ Set.range ent)
    have inserted : conjClass (g * wordValue θ (rest v ++ l')) ≤
        conjClass (g * wordValue θ ((ent v).flip :: l')) * conjClass (wordValue θ (M v)) :=
      calc _ = conjClass (g * wordValue θ (rest v ++ [ent v]) * wordValue θ ((ent v).flip :: l')) := by
            cases hb : (ent v).2 <;> simp [Dart.flip, hb, mul_assoc]
        _ ≤ _ := by
            rw [conjClass_congr (isConj_wordValue θ (forest.isRotated v))]
            exact conjClass_insert_le ..
    have trivial : wordValue ψ ((ent v).flip :: w) = wordValue ψ w := by simp [Dart.flip, kill]
    grw [trivial, ih, prod_cons, ← mul_assoc, List.filter_append, kept,
      List.filter_cons_of_neg (by simp), inserted,
      List.filter_cons_of_pos (by grind [forest.flip_ne])]

end

theorem IsEntryForest.exists_wordValue_eq_one [Fintype V] (once : (dartsOf M).Nodup) (ψ : E → G) :
    ∃ θ, (∀ a, (∀ v, a ≠ (ent v).1) → θ a = ψ a) ∧ ∀ v ∈ K, wordValue θ (M v) = 1 := by
  classical
  obtain ⟨rank, lower⟩ := forest.exists_rank
  induction K using Finset.induction_on_min_value rank with
  | empty => exact ⟨ψ, by simp⟩
  | insert v K h least ih =>
    obtain ⟨θ, same, one⟩ := ih
    let g := wordValue θ (rest v)
    let θ' := Function.update θ (ent v).1 (bif (ent v).2 then g⁻¹ else g)
    have here : wordValue θ' (rest v) = g :=
      wordValue_update (forest.notMem v v) fun mem =>
        (lower v v (by simp [mem, forest.mem_iff])).false
    refine ⟨θ', by grind, forall_mem_insert .. |>.2 ⟨?_, fun u hu => ?_⟩⟩
    · have cancels : wordValue θ' (rest v ++ [ent v]) = 1 := by
        rw [wordValue_append, here]
        cases hb : (ent v).2 <;> simp [θ', hb]
      exact isConj_one_left.1 (cancels ▸ isConj_wordValue θ' (forest.isRotated v))
    · rw [wordValue_update (by grind [(nodup_dartsOf.1 once).2 u v, forest.mem_iff]) (by grind),
        one u hu]

end PlaneNet
