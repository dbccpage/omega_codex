import Aleph.«0.4.2.3.1.SignedCutMomentParity»

/-!
# Decomposition of even edge supports
Source: PO-000 §6.6.1. A graphic circuit is represented by its unordered
edge support: a nonempty even set with no nonempty proper even subset.
The partition below preserves edge identities, including parallel edges.
AuthorityEffect: None.
-/
namespace Aleph.SignedCutProducts

set_option autoImplicit false

def EvenDegrees (left right : Nat → Nat) (edges : List Nat) : Prop :=
  ∀ v, vertexMultiplicity left right edges v % 2 = 0

def GraphicCircuit (left right : Nat → Nat) (edges : List Nat) : Prop :=
  edges.Nodup ∧ edges ≠ [] ∧ EvenDegrees left right edges ∧
    ∀ a b, edges.Perm (a ++ b) → EvenDegrees left right a → a ≠ [] → b = []

private theorem degree_split {edges a b : List Nat} (p : edges.Perm (a ++ b))
    (left right : Nat → Nat) (v : Nat) :
    vertexMultiplicity left right edges v =
      vertexMultiplicity left right a v + vertexMultiplicity left right b v := by
  unfold vertexMultiplicity
  rw [(p.map left).count_eq v, (p.map right).count_eq v]
  simp only [List.map_append, List.count_append]
  omega

private theorem join_append (a b : List (List Nat)) :
    joinEdges (a ++ b) = joinEdges a ++ joinEdges b := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [joinEdges, ih, List.append_assoc]

theorem evenDegrees_partition (left right : Nat → Nat) (edges : List Nat)
    (distinct : edges.Nodup) (even : EvenDegrees left right edges) :
    ∃ cycles, edges.Perm (joinEdges cycles) ∧ ∀ c ∈ cycles, GraphicCircuit left right c := by
  by_cases empty : edges = []
  · subst edges
    exact ⟨[], .nil, by simp⟩
  by_cases split : ∃ a b : List Nat, edges.Perm (a ++ b) ∧ EvenDegrees left right a ∧
      a ≠ [] ∧ b ≠ []
  · obtain ⟨a, b, p, ea, ha, hb⟩ := split
    have len := p.length_eq
    rw [List.length_append] at len
    have apos := List.length_pos_iff.mpr ha
    have bpos := List.length_pos_iff.mpr hb
    have nda := (p.nodup_iff.mp distinct).sublist (List.sublist_append_left a b)
    have ndb := (p.nodup_iff.mp distinct).sublist (List.sublist_append_right a b)
    have eb : EvenDegrees left right b := by
      intro v
      have := even v
      have := ea v
      have := degree_split p left right v
      omega
    obtain ⟨as, pa, va⟩ := evenDegrees_partition left right a nda ea
    obtain ⟨bs, pb, vb⟩ := evenDegrees_partition left right b ndb eb
    refine ⟨as ++ bs, ?_, ?_⟩
    · rw [join_append]
      exact p.trans (pa.append pb)
    · intro c hc
      exact (List.mem_append.mp hc).elim (va c) (vb c)
  · refine ⟨[edges], by simp [joinEdges], ?_⟩
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    refine ⟨distinct, empty, even, ?_⟩
    intro a b p ea ha
    apply Classical.byContradiction
    intro hb
    exact split ⟨a, b, p, ea, ha, hb⟩
termination_by edges.length
decreasing_by all_goals rw [p.length_eq, List.length_append]; omega

/-- The signed moment comparison requires only an enumeration covering the
endpoints. Even-degree terms now construct their own circuit partition. -/
theorem expandedMomentNumerator_eq_of_circuit_agreement
    (left right : Nat → Nat) (vertices : List Nat) (magnitudes s t : Nat → Int)
    (hs : ∀ e, s e * s e = 1) (ht : ∀ e, t e * t e = 1)
    (tuples : List (List Nat)) (order : Nat)
    (covered : ∀ edges ∈ tuples, ∀ e ∈ edges, left e ∈ vertices ∧ right e ∈ vertices)
    (bounded : ∀ edges ∈ tuples, edges.length ≤ order)
    (agree : ∀ c, GraphicCircuit left right c → c.length ≤ order →
      signProduct s c = signProduct t c) :
    expandedMomentNumerator left right vertices magnitudes s tuples =
      expandedMomentNumerator left right vertices magnitudes t tuples := by
  apply expandedMomentNumerator_eq_of_cycle_agreement left right vertices magnitudes s t
    hs ht tuples order (GraphicCircuit left right) bounded _ agree
  intro edges member
  by_cases odd : ∃ v ∈ vertices, vertexMultiplicity left right edges v % 2 = 1
  · exact Or.inl odd
  right
  apply evenDegrees_partition left right _ (oddEdges_nodup edges)
  intro v
  rw [vertexMultiplicity_oddEdges]
  by_cases hv : v ∈ vertices
  · have hne : vertexMultiplicity left right edges v % 2 ≠ 1 := fun h => odd ⟨v, hv, h⟩
    omega
  · have absent (f : Nat → Nat) (hf : ∀ e ∈ edges, f e ∈ vertices) : v ∉ edges.map f := by
      intro h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact hv (hf e he)
    simp [vertexMultiplicity, List.count_eq_zero.mpr (absent left (fun e he => (covered edges member e he).1)),
      List.count_eq_zero.mpr (absent right (fun e he => (covered edges member e he).2))]

#print axioms evenDegrees_partition
#print axioms expandedMomentNumerator_eq_of_circuit_agreement

end Aleph.SignedCutProducts
