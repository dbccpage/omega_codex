namespace ComputationReview.GateCost

variable {V : Type} (leaf : V → Prop) (add mul : V → V → V)

-- Histories are newest first. Membership permits fan-out and either operand may be reused.
inductive Operation (x y : V) : V → Prop where
  | sum : Operation x y (add x y)
  | product : Operation x y (mul x y)

def Available (xs : List V) (x : V) : Prop := leaf x ∨ x ∈ xs

inductive Ops : List V → Prop where
  | empty : Ops []
  | gate {xs x y z} : Ops xs → Available leaf xs x → Available leaf xs y →
      Operation add mul x y z → Ops (z :: xs)

inductive Rows : List V → Prop where
  | empty : Rows []
  | input {xs x} : Rows xs → leaf x → Rows (x :: xs)
  | gate {xs x y z} : Rows xs → x ∈ xs → y ∈ xs → Operation add mul x y z →
      Rows (z :: xs)

private theorem materialize {xs : List V} {x : V} (h : Rows leaf add mul xs)
    (operand : Available leaf xs x) :
    ∃ ys, Rows leaf add mul ys ∧ x ∈ ys ∧ xs ⊆ ys ∧ ys.length ≤ xs.length + 1 := by
  rcases operand with fresh | earlier
  · exact ⟨x :: xs, .input h fresh, by simp, List.subset_cons_self _ _, by simp⟩
  · exact ⟨xs, h, earlier, fun _ a => a, by omega⟩

theorem materialize_operations {xs : List V} (h : Ops leaf add mul xs) :
    ∃ ys, Rows leaf add mul ys ∧ xs ⊆ ys ∧ ys.length ≤ 3 * xs.length := by
  induction h with
  | empty => exact ⟨[], .empty, fun _ a => a, by simp⟩
  | @gate xs x y z _ hx hy op ih =>
    obtain ⟨before, hb, sub, bound⟩ := ih
    obtain ⟨first, hf, hasX, sub1, len1⟩ :=
      materialize leaf add mul hb (hx.elim Or.inl (fun mem => Or.inr (sub mem)))
    obtain ⟨second, hs, hasY, sub2, len2⟩ :=
      materialize leaf add mul hf (hy.elim Or.inl (fun mem => Or.inr (sub1 (sub mem))))
    refine ⟨z :: second, .gate hs (sub2 hasX) hasY op, ?_, ?_⟩
    · exact List.cons_subset_cons _ (fun a ha => sub2 (sub1 (sub ha)))
    · simp only [List.length_cons]
      omega

-- Deleting the explicit leaf rows preserves access to all previously computed values.
theorem erase_inputs {ys : List V} (h : Rows leaf add mul ys) :
    ∃ xs, Ops leaf add mul xs ∧ (∀ y ∈ ys, Available leaf xs y) ∧ xs.length ≤ ys.length := by
  induction h with
  | empty => exact ⟨[], .empty, by simp, by simp⟩
  | @input ys x _ hx ih =>
    obtain ⟨xs, ops, keep, len⟩ := ih
    refine ⟨xs, ops, ?_, by simp only [List.length_cons]; omega⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | older
    · exact Or.inl hx
    · exact keep y older
  | @gate ys x y z _ hx hy op ih =>
    obtain ⟨xs, ops, keep, len⟩ := ih
    refine ⟨z :: xs, .gate ops (keep x hx) (keep y hy) op, ?_, by simpa using len⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | older
    · exact Or.inr (by simp)
    · exact (keep v older).elim Or.inl (fun mem => Or.inr (List.mem_cons_of_mem _ mem))

theorem output_bound {xs : List V} {v : V} (h : Ops leaf add mul xs)
    (out : Available leaf xs v) :
    ∃ ys, Rows leaf add mul ys ∧ v ∈ ys ∧ ys.length ≤ max 1 (3 * xs.length) := by
  rcases out with fresh | older
  · exact ⟨[v], .input .empty fresh, by simp, Nat.le_max_left _ _⟩
  · obtain ⟨ys, hr, sub, len⟩ := materialize_operations leaf add mul h
    exact ⟨ys, hr, sub older, Nat.le_trans len (Nat.le_max_right _ _)⟩

theorem direct_leaf_minimum {v : V} (hv : leaf v) :
    Available leaf [] v ∧ Rows leaf add mul [v] ∧
      ∀ ys : List V, v ∈ ys → 1 ≤ ys.length := by
  refine ⟨Or.inl hv, .input .empty hv, ?_⟩
  intro ys mem
  cases ys <;> simp_all

end ComputationReview.GateCost
