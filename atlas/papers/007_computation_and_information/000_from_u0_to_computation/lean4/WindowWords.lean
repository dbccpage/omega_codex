namespace ComputationReview.WindowWords

abbrev Bits := Nat → Bool

/-- Left multiplication by the binary matrix 1 + E(j,j+1) on a column. -/
def shear (j : Nat) (v : Bits) (k : Nat) : Bool :=
  if k = j then v j ^^ v (j + 1) else v k

-- A single set bit in the third position separates the two orders.
private theorem adjacent_split (j : Nat) :
    ∃ v : Bits, shear j (shear (j + 1) v) ≠ shear (j + 1) (shear j v) := by
  let v : Bits := fun k => if k = j + 2 then true else false
  refine ⟨v, fun same => ?_⟩
  have h := congrFun same j
  have h01 : j ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_self j)
  have h12 : j + 1 ≠ j + 2 := Nat.ne_of_lt (Nat.lt_succ_self _)
  have h02 : j ≠ j + 2 := Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self j) (Nat.lt_succ_self _))
  simp only [shear, v, if_pos rfl, if_neg h01, if_neg h02, if_neg h12] at h
  exact Bool.noConfusion h

theorem shear_commutes_iff (i j : Nat) :
    (∀ v, shear i (shear j v) = shear j (shear i v)) ↔
      i + 1 ≠ j ∧ j + 1 ≠ i := by
  constructor
  · intro same
    constructor
    · rintro rfl
      obtain ⟨v, hv⟩ := adjacent_split i
      exact hv (same v)
    · rintro rfl
      obtain ⟨v, hv⟩ := adjacent_split j
      exact hv (same v).symm
  · rintro ⟨hi, hj⟩ v
    by_cases eq : i = j
    · subst j
      rfl
    · funext k
      by_cases ki : k = i
      · subst k
        simp [shear, eq, hi]
      · by_cases kj : k = j
        · subst k
          simp [shear, ki, hj]
        · simp [shear, ki, kj]

/-- Words execute from left to right. -/
def run : List Nat → Bits → Bits
  | [], v => v
  | j :: js, v => run js (shear j v)

private theorem slide (i : Nat) (js : List Nat)
    (clear : ∀ j ∈ js, i + 1 ≠ j ∧ j + 1 ≠ i) (v : Bits) :
    shear i (run js v) = run js (shear i v) := by
  induction js generalizing v with
  | nil => rfl
  | cons j js ih =>
    change shear i (run js (shear j v)) = run js (shear j (shear i v))
    rw [ih (fun k hk => clear k (List.mem_cons_of_mem j hk))]
    rw [(shear_commutes_iff i j).2 (clear j (by simp))]

/-- Two declared sets of instructions can be reordered as whole words exactly
    when neither set contains a neighbour of an instruction in the other. -/
theorem words_commute_iff (left right : Nat → Prop) :
    (∀ xs ys : List Nat, (∀ i ∈ xs, left i) → (∀ j ∈ ys, right j) →
      ∀ v, run xs (run ys v) = run ys (run xs v)) ↔
    (∀ i j, left i → right j → i + 1 ≠ j ∧ j + 1 ≠ i) := by
  constructor
  · intro same i j hi hj
    apply (shear_commutes_iff i j).1
    exact same [i] [j] (by simpa using hi) (by simpa using hj)
  · intro clear xs ys hx hy v
    induction xs generalizing v with
    | nil => rfl
    | cons i xs ih =>
      change run xs (shear i (run ys v)) = run ys (run xs (shear i v))
      rw [slide i ys (fun j hj => clear i j (hx i (by simp)) (hy j hj))]
      exact ih (fun k hk => hx k (List.mem_cons_of_mem i hk)) (shear i v)

/-- An instruction is active only inside a window that fits entirely on the board. -/
def inside (board start width j : Nat) : Prop :=
  start + width ≤ board ∧ start ≤ j ∧ j + 2 ≤ start + width

theorem disjoint_windows_commute {board p n q m : Nat} (separate : p + n ≤ q)
    (xs ys : List Nat) (hx : ∀ i ∈ xs, inside board p n i)
    (hy : ∀ j ∈ ys, inside board q m j) (v : Bits) :
    run xs (run ys v) = run ys (run xs v) := by
  apply ((words_commute_iff (inside board p n) (inside board q m)).2 ?_) xs ys hx hy v
  intro i j hi hj
  have gap : i + 1 < j := Nat.le_trans hi.2.2 (Nat.le_trans separate hj.2.1)
  exact ⟨Nat.ne_of_lt gap, Ne.symm (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self i)
    (Nat.lt_trans gap (Nat.lt_succ_self j))))⟩

end ComputationReview.WindowWords
