import Nc.Uni.PM

namespace ComputationReview.PointerRead

open Nc.Uni Nc.Uni.Mach

/-- In a trace numbered from zero, a record exists at read time if it was present
initially or was allocated by a strictly earlier row. The entire record is compared. -/
def Available {R : Type*} {T : ℕ} (initial : List R) (alloc read : Fin T → R) : Prop :=
  ∀ i, read i ∈ initial ∨ ∃ j : Fin T, j.val < i.val ∧ alloc j = read i

/-- Exact recovery of temporal availability from a pooled trace and consecutive fresh addresses.
Initial records can have arbitrary addresses and need not be unique. -/
theorem available_iff {R : Type*} {T base : ℕ} {initial : List R}
    {alloc read : Fin T → R} (addr : R → ℕ)
    (fresh : ∀ i, addr (alloc i) = base + 1 + i.val) :
    Available initial alloc read ↔
      (∀ i, read i ∈ initial ∨ ∃ j, alloc j = read i) ∧
      (∀ i, read i ∈ initial ∨ addr (read i) ≤ base + i.val) := by
  constructor
  · intro h
    constructor
    · intro i
      rcases h i with old | ⟨j, _, eqn⟩
      · exact Or.inl old
      · exact Or.inr ⟨j, eqn⟩
    · intro i
      rcases h i with old | ⟨j, lt, eqn⟩
      · exact Or.inl old
      · right
        rw [← eqn, fresh]
        omega
  · rintro ⟨pool, age⟩ i
    rcases pool i with old | ⟨j, eqn⟩
    · exact Or.inl old
    rcases age i with old | bound
    · exact Or.inl old
    · right
      refine ⟨j, ?_, eqn⟩
      rw [← eqn, fresh] at bound
      omega

variable {A M K : Type*} {P : Mach A M K}

/-- On the upstream global check, the full heap-membership test is already paid.
The remaining per-read question is whether that record was initially present or old enough. -/
theorem global_read_time {σ : State (M := M) (K := K)} {tr : List P.Step} (h : GV σ tr) :
    Available σ.heap (fun i : Fin tr.length => al tr[i.val])
        (fun i : Fin tr.length => ld tr[i.val]) ↔
      ∀ i : Fin tr.length, ld tr[i.val] ∈ σ.heap ∨ (ld tr[i.val]).2 0 ≤ σ.n + i.val := by
  have fresh (i : Fin tr.length) : (al tr[i.val]).2 0 = σ.n + 1 + i.val := by
    change tr[i.val].2 8 = _
    have hi := congrArg (fun xs : List ℕ => xs[i.val]?) h.fresh
    simpa [List.getElem?_map, i.isLt] using hi
  rw [available_iff (fun r : Rec K => r.2 0) fresh, and_iff_right_iff_imp]
  intro _ i
  have member := List.mem_append.mp (h.load _ (List.getElem_mem (l := tr) (n := i.val) i.isLt))
  rcases member with old | allocated
  · exact Or.inl old
  · obtain ⟨s, hs, eqn⟩ := List.mem_map.mp allocated
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    exact Or.inr ⟨⟨j, hj⟩, eqn⟩

private def one : Mach Unit Unit Unit where
  Rl := Unit
  src _ := ()
  dst _ := ()
  rd _ := none
  lk _ := ()
  la _ := 0
  ak _ := ()
  af _ _ := 0
  dr _ _ := 0
  wt _ := ()
  m0 := ()
  mh := ()
  kN := ()

private def start : State (M := Unit) (K := Unit) :=
  ⟨(), fun _ => 1, [((), ![0, 0, 0, 0])], 0, []⟩

private def row : one.Step := ((), fun _ => 1)

/-- The pooled checker accepts a row whose only possible source is its own allocation. -/
theorem self_read : GV start [row] ∧ ¬ Seq one start [row] := by
  constructor
  · refine ⟨rfl, fun _ => ⟨1, rfl⟩, rfl, rfl, ?_⟩
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · intro h
    have eqn := List.mem_singleton.mp h.1.load
    have bad : (1 : ℕ) = 0 := congrArg (fun r : Rec Unit => r.2 0) eqn
    exact Nat.noConfusion bad

/-- Both initial heap conditions of Closed hold in the control. Register zero alone
already exceeds the address counter. -/
theorem initial_terms :
    (∀ r ∈ start.heap, ∀ i, r.2 i ≤ start.n) ∧
    (∀ j ≤ start.n, ∃ r ∈ start.heap, r.2 0 = j) ∧ start.n < start.regs 0 := by
  refine ⟨?_, ?_, by decide⟩
  · intro r hr i
    obtain rfl := List.mem_singleton.mp hr
    fin_cases i <;> decide
  · intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact ⟨_, List.mem_singleton_self _, rfl⟩

#print axioms available_iff
#print axioms global_read_time
#print axioms self_read
#print axioms initial_terms

end ComputationReview.PointerRead
