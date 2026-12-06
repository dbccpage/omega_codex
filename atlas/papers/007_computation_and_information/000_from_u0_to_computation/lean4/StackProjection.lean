namespace StackProjection

-- A stack lists its top first. An empty stack reports none at its top.
theorem same_prefix_iff_same_reports (depth : Nat) (xs ys : List Bool) :
    xs.take depth = ys.take depth ↔ ∀ i < depth, xs[i]? = ys[i]? := by
  constructor
  · intro h i hi
    simpa only [List.getElem?_take_of_lt hi] using
      congrArg (fun w : List Bool => w[i]?) h
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i < depth
    · simpa only [List.getElem?_take_of_lt hi] using h i hi
    · have lx : (xs.take depth).length ≤ i := by simp; omega
      have ly : (ys.take depth).length ≤ i := by simp; omega
      rw [List.getElem?_eq_none lx, List.getElem?_eq_none ly]

theorem window_after_pops (pops width : Nat) (w : List Bool) :
    (w.drop pops).take width = (w.take (pops + width)).drop pops :=
  List.take_drop

-- No function of the first depth bits alone can return the next bit for all stacks.
theorem no_next_report (depth : Nat) :
    ¬ ∃ predict : List Bool → Option Bool, ∀ w : List Bool, predict (w.take depth) = w[depth]? := by
  rintro ⟨predict, correct⟩
  let seen := List.replicate depth false
  have bound : seen.length = depth := by simp [seen]
  have obs (b : Bool) : predict seen = some b := by
    have h := correct (seen ++ [b])
    rw [← bound, List.take_left, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h
    exact h
  exact Bool.noConfusion (Option.some.inj ((obs false).symm.trans (obs true)))

theorem one_fewer_bit_fails (pops last : Nat) :
    ¬ ∃ predict : List Bool → List Bool,
      ∀ w : List Bool, predict (w.take (pops + last)) = (w.drop pops).take (last + 1) := by
  rintro ⟨predict, correct⟩
  apply no_next_report (pops + last)
  refine ⟨fun seen => (predict seen)[last]?, ?_⟩
  intro w
  change (predict (w.take (pops + last)))[last]? = _
  rw [correct, List.getElem?_take_of_lt (Nat.lt_succ_self last), List.getElem?_drop]

-- A pop can be computed on the visible part if the rest is kept for reassembly.
theorem framed_pop (depth : Nat) (w : List Bool) :
    w.tail = (w.take (depth + 1)).tail ++ w.drop (depth + 1) := by
  cases w with
  | nil => rfl
  | cons b rest => exact (List.take_append_drop depth rest).symm

-- In a tableau the two clauses guarded by the selected row length enforce copying.
theorem guarded_copy (enabled old new : Bool) :
    (((!enabled || !new || old) && (!enabled || new || !old)) = true) ↔
      (enabled = true → new = old) := by
  cases enabled <;> cases old <;> cases new <;> decide

end StackProjection
