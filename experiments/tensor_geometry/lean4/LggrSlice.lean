/-
  LggrSlice.lean

  The finite slice-rank content of the LGGR candidate of commission §8:
  `S = D_ABC(5)` versus `T = D_AB(2) ⊕ D_AC(2) ⊕ D_BC(2)`.

  What is proved here (Lean 4 core only, no Mathlib, no
  `sorry`/`admit`/`axiom`/`native_decide`):

  * `SliceRankLE T5 3`: `T` has an explicit decomposition into three
    slices (one per wire block), so `sliceRank(T) ≤ 3`.
  * `SliceRankLE S5 5`: `S` has a decomposition into five slices.

  What is *not* proved here, and is fenced accordingly in the paper
  and the claim ledger: `sliceRank(S) = 5` requires the lower bound
  `sliceRank(D₃(n)) ≥ n`, a standard theorem of the slice-rank
  literature whose proof is not reproduced in this pass (the
  flattening ranks of both tensors, which are `5` for both and
  therefore do *not* separate them, are checked exactly in
  `../code/finite_checks.py`). In particular, nothing in this file
  licenses an inference from the single-copy slice-rank comparison to
  an *asymptotic* restriction obstruction: that inference additionally
  needs the behaviour of slice rank under tensor powers and under the
  subexponential diagonal factor in the definition of `≾`, neither of
  which is established here.
-/

/-- An order-3 tensor over `Int` with index types `α`, `β`, `γ`. -/
def Tensor3 (α β γ : Type) : Type := α → β → γ → Int

/-- Case split on `Fin 5`. -/
theorem fin5_cases (a : Fin 5) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
  have h : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 := by
    have hlt := a.isLt
    omega
  rcases h with h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))

/-- A slice term: a vector along one axis times an arbitrary matrix
    along the other two. -/
inductive SliceTerm (α β γ : Type)
  | aSlice (u : α → Int) (M : β → γ → Int) : SliceTerm α β γ
  | bSlice (v : β → Int) (N : α → γ → Int) : SliceTerm α β γ
  | cSlice (w : γ → Int) (P : α → β → Int) : SliceTerm α β γ

/-- The tensor presented by a slice term. -/
def sliceVal {α β γ : Type} : SliceTerm α β γ → Tensor3 α β γ
  | .aSlice u M => fun a b c => u a * M b c
  | .bSlice v N => fun a b c => v b * N a c
  | .cSlice w P => fun a b c => w c * P a b

/-- The tensor presented by a list of slice terms. -/
def sliceSum {α β γ : Type} :
    List (SliceTerm α β γ) → Tensor3 α β γ
  | [] => fun _ _ _ => 0
  | t :: l => fun a b c => sliceVal t a b c + sliceSum l a b c

/-- `SliceRankLE T r`: `T` is a sum of at most `r` slice terms.
    This is the finite content of `sliceRank(T) ≤ r`. -/
def SliceRankLE {α β γ : Type} (T : Tensor3 α β γ) (r : Nat) : Prop :=
  ∃ l, l.length ≤ r ∧ T = sliceSum l

/-- The basis vector at position `k` (by value), on `Fin 5`. -/
def evec5 (k : Nat) : Fin 5 → Int := fun t => if t.val = k then 1 else 0

/-- `S = D_ABC(5)`: the 5-valued diagonal tensor on all three axes. -/
def S5 : Tensor3 (Fin 5) (Fin 5) (Fin 5) := fun a b c =>
  if a = b ∧ b = c then 1 else 0

/-- `T = D_AB(2) ⊕ D_AC(2) ⊕ D_BC(2)`, by its block formula:
    block 1 (the `AB` wire) at `a, b < 2`, `c = 0`, `a = b`;
    block 2 (the `AC` wire) at `2 ≤ a < 4`, `b = 2`, `1 ≤ c < 3`,
    `a = c + 1` (the wire's `C`-range starts at offset `1`, the
    `C`-shape of the first summand — this is the post's `direct_sum`
    placement, not an aligned placement);
    block 3 (the `BC` wire) at `a = 4`, `3 ≤ b, c`, `b = c`.
    This is exactly the iterated direct sum of the three wires, in
    the post's `direct_sum` placement; agreement of the two
    constructions on all 125 entries is checked in
    `../code/finite_checks.py`. -/
def T5 : Tensor3 (Fin 5) (Fin 5) (Fin 5) := fun a b c =>
  if (a.val < 2 ∧ b.val < 2 ∧ c.val = 0 ∧ a.val = b.val) then 1
  else if (2 ≤ a.val ∧ a.val < 4 ∧ b.val = 2 ∧ 1 ≤ c.val ∧ c.val < 3
      ∧ a.val = c.val + 1) then 1
  else if (a.val = 4 ∧ 3 ≤ b.val ∧ 3 ≤ c.val ∧ b.val = c.val) then 1
  else 0

/-- The `AB`-wire block of `T`, as a `C`-slice: it lives at `c = 0`. -/
def blockAB : SliceTerm (Fin 5) (Fin 5) (Fin 5) :=
  .cSlice (evec5 0) (fun a b =>
    if a.val < 2 ∧ b.val < 2 ∧ a.val = b.val then 1 else 0)

/-- The `AC`-wire block of `T`, as a `B`-slice: it lives at `b = 2`. -/
def blockAC : SliceTerm (Fin 5) (Fin 5) (Fin 5) :=
  .bSlice (evec5 2) (fun a c =>
    if 2 ≤ a.val ∧ a.val < 4 ∧ 1 ≤ c.val ∧ c.val < 3 ∧ a.val = c.val + 1
    then 1 else 0)

/-- The `BC`-wire block of `T`, as an `A`-slice: it lives at `a = 4`. -/
def blockBC : SliceTerm (Fin 5) (Fin 5) (Fin 5) :=
  .aSlice (evec5 4) (fun b c =>
    if 3 ≤ b.val ∧ 3 ≤ c.val ∧ b.val = c.val then 1 else 0)

/-- `sliceRank(T) ≤ 3`: the three blocks are three slices.
    Checked entry by entry (125 entries, `decide`). -/
theorem T5_sliceRank_le_3 : SliceRankLE T5 3 :=
  ⟨[blockAB, blockAC, blockBC], by decide, by
    funext a b c
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl <;> decide⟩

/-- `sliceRank(S) ≤ 5`: the five diagonal slices. (The matching lower
    bound is the fenced literature input discussed in the header.) -/
theorem S5_sliceRank_le_5 : SliceRankLE S5 5 :=
  ⟨[ .aSlice (evec5 0) (fun b c => if b.val = 0 ∧ c.val = 0 then 1 else 0),
     .aSlice (evec5 1) (fun b c => if b.val = 1 ∧ c.val = 1 then 1 else 0),
     .aSlice (evec5 2) (fun b c => if b.val = 2 ∧ c.val = 2 then 1 else 0),
     .aSlice (evec5 3) (fun b c => if b.val = 3 ∧ c.val = 3 then 1 else 0),
     .aSlice (evec5 4) (fun b c => if b.val = 4 ∧ c.val = 4 then 1 else 0) ],
   by decide, by
    funext a b c
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases b with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl <;> decide⟩

/-! ## Axiom audit (output recorded in `../docs/verification.md`) -/

#print axioms T5_sliceRank_le_3
#print axioms S5_sliceRank_le_5
