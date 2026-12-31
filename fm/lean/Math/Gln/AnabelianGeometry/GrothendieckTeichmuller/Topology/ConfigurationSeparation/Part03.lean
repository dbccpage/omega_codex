import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSeparation.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace LaminarTelescoping
open NestedConfigurationExpansion
open Classical

variable {I : Type}

def rp (S : Set I) (i : I) : I := if h : S.Nonempty then h.some else i

lemma representative_eq {S : Set I} (h : S.Nonempty) (i : I) : rp S i = h.some := by
  simp [rp, h]

lemma representative_mem {S : Set I} {i : I} (hi : i ∈ S) : rp S i ∈ S := by
  rw [representative_eq ⟨i, hi⟩]; exact Set.Nonempty.some_mem _

lemma representative_congr {S : Set I} {i j : I} (hi : i ∈ S) (hj : j ∈ S) : rp S i = rp S j := by
  rw [representative_eq ⟨i, hi⟩, representative_eq ⟨j, hj⟩]

def Kid (L : List (Set I)) (A : Set I) (i : I) : Set I := {j | Sib L A i j}

lemma Sib_self (L : List (Set I)) (A : Set I) (i : I) : Sib L A i i := Or.inl rfl

lemma sibling_swap {L : List (Set I)} {A : Set I} {i j : I} (h : Sib L A i j) : Sib L A j i := by
  rcases h with h | ⟨B, hB, hBA, hi, hj⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨B, hB, hBA, hj, hi⟩

lemma sibling_trans_of_laminar {L : List (Set I)} (hL : Lam L) {A : Set I} {i j k : I}
    (h1 : Sib L A i j) (h2 : Sib L A j k) : Sib L A i k := by
  rcases h1 with h1 | ⟨B, hB, hBA, hi, hj⟩
  · subst h1; exact h2
  rcases h2 with h2 | ⟨B', hB', hBA', hj', hk⟩
  · subst h2; exact Or.inr ⟨B, hB, hBA, hi, hj⟩
  rcases hL B hB B' hB' with h | h | h
  · exact Or.inr ⟨B', hB', hBA', h hi, hk⟩
  · exact Or.inr ⟨B, hB, hBA, hi, h hk⟩
  · exact (Set.disjoint_left.1 h hj hj').elim

lemma child_eq_iff_sibling {L : List (Set I)} (hL : Lam L) {A : Set I} {i j : I} :
    Kid L A i = Kid L A j ↔ Sib L A i j := by
  constructor
  · intro h
    have : j ∈ Kid L A i := by rw [h]; exact Sib_self L A j
    exact this
  · intro h; ext x
    show Sib L A i x ↔ Sib L A j x
    exact ⟨fun hx => sibling_trans_of_laminar hL (sibling_swap h) hx, fun hx => sibling_trans_of_laminar hL h hx⟩

lemma chain_max {α : Type} [PartialOrder α] (S : Finset α) (hS : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a) : ∃ M ∈ S, ∀ B ∈ S, B ≤ M := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a S ha ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · subst h; exact ⟨a, by simp, by simp⟩
    · obtain ⟨M, hM, hMB⟩ := ih h (fun x hx y hy =>
        hc x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      rcases hc a (Finset.mem_insert_self a S) M (Finset.mem_insert_of_mem hM) with h1 | h1
      · refine ⟨M, Finset.mem_insert_of_mem hM, ?_⟩
        intro B hB; rcases Finset.mem_insert.1 hB with rfl | hB
        · exact h1
        · exact hMB B hB
      · refine ⟨a, Finset.mem_insert_self a S, ?_⟩
        intro B hB; rcases Finset.mem_insert.1 hB with rfl | hB
        · exact le_rfl
        · exact (hMB B hB).trans h1

lemma chain_min {α : Type} [PartialOrder α] (S : Finset α) (hS : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a) : ∃ M ∈ S, ∀ B ∈ S, M ≤ B := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a S ha ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · subst h; exact ⟨a, by simp, by simp⟩
    · obtain ⟨M, hM, hMB⟩ := ih h (fun x hx y hy =>
        hc x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))
      rcases hc a (Finset.mem_insert_self a S) M (Finset.mem_insert_of_mem hM) with h1 | h1
      · refine ⟨a, Finset.mem_insert_self a S, ?_⟩
        intro B hB; rcases Finset.mem_insert.1 hB with rfl | hB
        · exact le_rfl
        · exact h1.trans (hMB B hB)
      · refine ⟨M, Finset.mem_insert_of_mem hM, ?_⟩
        intro B hB; rcases Finset.mem_insert.1 hB with rfl | hB
        · exact h1
        · exact hMB B hB

lemma cmp_of_mem {L : List (Set I)} (hL : Lam L) {B B' : Set I} (hB : B ∈ L) (hB' : B' ∈ L)
    {i : I} (hi : i ∈ B) (hi' : i ∈ B') : B ⊆ B' ∨ B' ⊆ B := by
  rcases hL B hB B' hB' with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (Set.disjoint_left.1 h hi hi').elim

lemma mem_nodes_iff {L : List (Set I)} {A : Set I} : A ∈ nd L ↔ A = Set.univ ∨ A ∈ L := by
  simp [nd]

lemma subset_or_subset_of_mem_nodes {L : List (Set I)} (hL : Lam L) {B B' : Set I} (hB : B ∈ nd L) (hB' : B' ∈ nd L)
    {i : I} (hi : i ∈ B) (hi' : i ∈ B') : B ⊆ B' ∨ B' ⊆ B := by
  rcases mem_nodes_iff.1 hB with h | hB
  · subst h; exact Or.inr (Set.subset_univ _)
  rcases mem_nodes_iff.1 hB' with h | hB'
  · subst h; exact Or.inl (Set.subset_univ _)
  exact cmp_of_mem hL hB hB' hi hi'

lemma child_mem {L : List (Set I)} (hL : Lam L) {A : Set I} {i : I} (h : ∃ B ∈ L, B ⊂ A ∧ i ∈ B) :
    Kid L A i ∈ L ∧ Kid L A i ⊂ A ∧ i ∈ Kid L A i := by
  obtain ⟨B0, hB0, hB0A, hiB0⟩ := h
  obtain ⟨M, hM, hMax⟩ := chain_max (L.toFinset.filter (fun B => B ⊂ A ∧ i ∈ B))
    ⟨B0, by simp [hB0, hB0A, hiB0]⟩ (by
      intro x hx y hy
      simp only [Finset.mem_filter, List.mem_toFinset] at hx hy
      exact cmp_of_mem hL hx.1 hy.1 hx.2.2 hy.2.2)
  simp only [Finset.mem_filter, List.mem_toFinset] at hM
  have hK : Kid L A i = M := by
    ext x
    show Sib L A i x ↔ x ∈ M
    constructor
    · rintro (hx | ⟨B, hB, hBA, hiB, hxB⟩)
      · rw [← hx]; exact hM.2.2
      · exact (show B ⊆ M from hMax B (by simp [hB, hBA, hiB])) hxB
    · intro hx; exact Or.inr ⟨M, hM.1, hM.2.1, hM.2.2, hx⟩
  rw [hK]; exact ⟨hM.1, hM.2.1, hM.2.2⟩

lemma child_subset {L : List (Set I)} {A : Set I} {i : I} (hi : i ∈ A) : Kid L A i ⊆ A := by
  rintro x (h | ⟨B, hB, hBA, -, hx⟩)
  · exact h ▸ hi
  · exact hBA.1 hx

lemma subset_child {L : List (Set I)} {A B : Set I} {i : I} (hB : B ∈ L) (hBA : B ⊂ A) (hi : i ∈ B) :
    B ⊆ Kid L A i :=
  fun x hx => Or.inr ⟨B, hB, hBA, hi, hx⟩

lemma child_eq_singleton {L : List (Set I)} {A : Set I} {i : I} (h : ¬ ∃ B ∈ L, B ⊂ A ∧ i ∈ B) :
    Kid L A i = {i} := by
  ext x
  show Sib L A i x ↔ x ∈ ({i} : Set I)
  constructor
  · rintro (hx | ⟨B, hB, hBA, hiB, -⟩)
    · exact hx.symm
    · exact (h ⟨B, hB, hBA, hiB⟩).elim
  · intro hx; exact Or.inl (Set.mem_singleton_iff.1 hx).symm

def cf (L : List (Set I)) (b : PlaneConfiguration I) (A : Set I) (i : I) : ℂ :=
  b.1 (rp (Kid L A i) i) - (if A = Set.univ then 0 else b.1 (rp A i))

lemma adm {L : List (Set I)} (hL : Lam L) (b : PlaneConfiguration I) : Adm L (cf L b) := by
  intro A _ i hi j hj
  have hsub : (if A = Set.univ then (0:ℂ) else b.1 (rp A i)) =
      (if A = Set.univ then 0 else b.1 (rp A j)) := by
    rw [representative_congr hi hj]
  unfold cf; rw [hsub, sub_left_inj]
  constructor
  · intro h
    have h' := b.2 h
    have h1 : Sib L A i (rp (Kid L A i) i) := representative_mem (S := Kid L A i) (Sib_self L A i)
    have h2 : Sib L A j (rp (Kid L A j) j) := representative_mem (S := Kid L A j) (Sib_self L A j)
    rw [h'] at h1
    exact sibling_trans_of_laminar hL h1 (sibling_swap h2)
  · intro h
    rw [(child_eq_iff_sibling hL).2 h, representative_congr (S := Kid L A j) (sibling_swap h) (Sib_self L A j)]

end LaminarTelescoping
end PadicSections.GrothendieckTeichmullerTheory
