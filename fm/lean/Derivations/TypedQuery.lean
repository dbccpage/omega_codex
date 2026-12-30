import Std

namespace GradeTwo.TypedQuery

/-- The typing projection of the decoded relations, with triples in source order
    (atom, column, variable or value). Identifiers are local to their sort. -/
structure Typing where
  bindsVar : List (Nat × Nat × Nat)
  bindsConst : List (Nat × Nat × Nat)
  typed : List (Nat × Nat)
  member : List (Nat × Nat)

def boundColumns (q : Typing) : List Nat :=
  (q.bindsVar ++ q.bindsConst).map (fun binding => binding.2.1)

def columnTypingTotal (q : Typing) : Bool :=
  (boundColumns q).all fun c => q.typed.any fun ct => ct.1 == c

/-- The original one_typed, one_type and constants_typed clauses. -/
structure LegacyTyping (q : Typing) : Prop where
  functional : ∀ c t u, (c, t) ∈ q.typed → (c, u) ∈ q.typed → t = u
  compatible : ∀ a c x b d t, (a, c, x) ∈ q.bindsVar → (c, t) ∈ q.typed →
    (b, d, x) ∈ q.bindsVar → (d, t) ∈ q.typed
  constantMember : ∀ a c v t, (a, c, v) ∈ q.bindsConst → (c, t) ∈ q.typed →
    (v, t) ∈ q.member

theorem column_typing_total_iff (q : Typing) :
    columnTypingTotal q = true ↔ ∀ c ∈ boundColumns q, ∃ t, (c, t) ∈ q.typed := by
  simp only [columnTypingTotal, List.all_eq_true, List.any_eq_true, beq_iff_eq]
  constructor
  · intro h c hc
    obtain ⟨⟨d, t⟩, hd, rfl⟩ := h c hc
    exact ⟨t, hd⟩
  · intro h c hc
    obtain ⟨t, ht⟩ := h c hc
    exact ⟨(c, t), ht, rfl⟩

/-- A bound variable has a type at every occurrence, and any type recorded
    at any of its occurrences equals that same type. -/
theorem bound_variable_has_one_type (q : Typing) (legacy : LegacyTyping q)
    (total : columnTypingTotal q = true) {a c x : Nat} (bound : (a, c, x) ∈ q.bindsVar) :
    ∃ t, ∀ b d, (b, d, x) ∈ q.bindsVar →
      (d, t) ∈ q.typed ∧ ∀ u, (d, u) ∈ q.typed → u = t := by
  have hc : c ∈ boundColumns q :=
    List.mem_map.mpr ⟨(a, c, x), List.mem_append_left _ bound, rfl⟩
  obtain ⟨t, ht⟩ := (column_typing_total_iff q).mp total c hc
  refine ⟨t, ?_⟩
  intro b d other
  have shared := legacy.compatible a c x b d t bound ht other
  exact ⟨shared, fun u hu => legacy.functional d u t hu shared⟩

theorem bound_constant_has_member_type (q : Typing) (legacy : LegacyTyping q)
    (total : columnTypingTotal q = true) {a c v : Nat} (bound : (a, c, v) ∈ q.bindsConst) :
    ∃ t, (c, t) ∈ q.typed ∧ (v, t) ∈ q.member ∧ ∀ u, (c, u) ∈ q.typed → u = t := by
  have hc : c ∈ boundColumns q :=
    List.mem_map.mpr ⟨(a, c, v), List.mem_append_right _ bound, rfl⟩
  obtain ⟨t, ht⟩ := (column_typing_total_iff q).mp total c hc
  exact ⟨t, ht, legacy.constantMember a c v t bound ht, fun u hu => legacy.functional c u t hu ht⟩

theorem missing_bound_column_refused (q : Typing) {c : Nat} (bound : c ∈ boundColumns q)
    (missing : ∀ t, (c, t) ∉ q.typed) : columnTypingTotal q = false := by
  cases h : columnTypingTotal q with
  | false => rfl
  | true =>
    obtain ⟨t, ht⟩ := (column_typing_total_iff q).mp h c bound
    exact False.elim (missing t ht)

end GradeTwo.TypedQuery
