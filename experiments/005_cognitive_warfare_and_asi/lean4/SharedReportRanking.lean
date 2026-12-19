import Init.Data.List.Perm

namespace SharedReportRanking

def Ranked {R : Type} (edge : R → R → Prop) (rank : R → Nat) : Prop :=
  ∀ a b, edge a b → rank a < rank b

def Chain {R : Type} (edge : R → R → Prop) (start : R) : List R → Prop
  | [] => True
  | v :: rest => edge start v ∧ Chain edge v rest

inductive Reaches {R : Type} (edge : R → R → Prop) : R → R → Prop where
  | single : edge a b → Reaches edge a b
  | cons : edge a b → Reaches edge b c → Reaches edge a c

def Acyclic {R : Type} (edge : R → R → Prop) : Prop :=
  ∀ a, ¬ Reaches edge a a

theorem ranking_excludes_cycles {R : Type} (edge : R → R → Prop) (rank : R → Nat)
    (ranked : Ranked edge rank) : Acyclic edge := by
  have increases {a b} (path : Reaches edge a b) : rank a < rank b := by
    induction path with
    | single e => exact ranked _ _ e
    | cons e _ ih => exact Nat.lt_trans (ranked _ _ e) ih
  exact fun a path => Nat.lt_irrefl (rank a) (increases path)

private theorem reaches_member {R : Type} (edge : R → R → Prop)
    (start v : R) (tail : List R) (chain : Chain edge start tail)
    (member : v ∈ tail) : Reaches edge start v := by
  induction tail generalizing start with
  | nil => simp at member
  | cons b rest ih =>
    rcases List.mem_cons.mp member with rfl | next
    · exact .single chain.1
    · exact .cons chain.1 (ih b chain.2 next)

theorem acyclic_chain_distinct {R : Type} (edge : R → R → Prop)
    (acyclic : Acyclic edge) (start : R) (tail : List R)
    (chain : Chain edge start tail) : (start :: tail).Nodup := by
  induction tail generalizing start with
  | nil => simp
  | cons b rest ih =>
    exact List.nodup_cons.mpr ⟨fun h => acyclic start (reaches_member edge start start _ chain h),
      ih b chain.2⟩

private theorem tail_covered {R : Type} (edge : R → R → Prop) (carrier : List R)
    (covered : ∀ a b, edge a b → b ∈ carrier) (start : R) (tail : List R)
    (chain : Chain edge start tail) : tail ⊆ carrier := by
  induction tail generalizing start with
  | nil => exact List.nil_subset _
  | cons b rest ih =>
    intro v member
    rcases List.mem_cons.mp member with rfl | next
    · exact covered _ _ chain.1
    · exact ih b chain.2 next

private theorem chain_snoc {R : Type} (edge : R → R → Prop) (start next : R)
    (tail : List R) (chain : Chain edge start tail)
    (step : edge (tail.getLastD start) next) : Chain edge start (tail ++ [next]) := by
  induction tail generalizing start with
  | nil => exact ⟨step, trivial⟩
  | cons b rest ih => exact ⟨chain.1, ih b chain.2 (by simpa only [List.getLastD_cons] using step)⟩

private theorem greatest_bounded (P : Nat → Prop) (cap : Nat) (someValue : ∃ n ≤ cap, P n) :
    ∃ n ≤ cap, P n ∧ ∀ m ≤ cap, P m → m ≤ n := by
  classical
  induction cap with
  | zero =>
    obtain ⟨n, bound, value⟩ := someValue
    exact ⟨n, bound, value, fun m hm _ => by omega⟩
  | succ cap ih =>
    by_cases top : P (cap + 1)
    · exact ⟨cap + 1, Nat.le_refl _, top, fun _ bound _ => bound⟩
    · have smaller : ∃ n ≤ cap, P n := by
        obtain ⟨n, bound, value⟩ := someValue
        have unequal : n ≠ cap + 1 := fun eq => top (eq ▸ value)
        exact ⟨n, by omega, value⟩
      obtain ⟨n, bound, value, maximal⟩ := ih smaller
      refine ⟨n, by omega, value, fun m hm good => maximal m ?_ good⟩
      have unequal : m ≠ cap + 1 := fun eq => top (eq ▸ good)
      omega

def WalkLengthTo {R : Type} (edge : R → R → Prop) (v : R) (n : Nat) : Prop :=
  ∃ start tail, Chain edge start tail ∧ tail.getLastD start = v ∧ tail.length = n

theorem acyclic_has_bounded_rank {R : Type} (edge : R → R → Prop) (carrier : List R)
    (covered : ∀ a b, edge a b → b ∈ carrier) (acyclic : Acyclic edge) :
    ∃ rank : R → Nat, Ranked edge rank ∧ ∀ v, rank v ≤ carrier.length := by
  classical
  have cap {v n} (walk : WalkLengthTo edge v n) : n ≤ carrier.length := by
    obtain ⟨start, tail, valid, _, rfl⟩ := walk
    have unique := (List.nodup_cons.mp (acyclic_chain_distinct edge acyclic start tail valid)).2
    exact unique.length_le_of_subset (tail_covered edge carrier covered start tail valid)
  have heights (v : R) := greatest_bounded (WalkLengthTo edge v) carrier.length
    ⟨0, Nat.zero_le _, v, [], trivial, rfl, rfl⟩
  let rank := fun v => Classical.choose (heights v)
  have spec v := Classical.choose_spec (heights v)
  refine ⟨rank, ?_, fun v => (spec v).1⟩
  intro a b step
  obtain ⟨start, tail, valid, ends, length⟩ := (spec a).2.1
  have longer : WalkLengthTo edge b (rank a + 1) := by
    refine ⟨start, tail ++ [b], chain_snoc edge start b tail valid (ends.symm ▸ step), ?_, ?_⟩
    · simp
    · simp [length, rank]
  exact (spec b).2.2 _ (cap longer) longer

theorem shared_rank_iff_acyclic {R : Type} (edge : R → R → Prop) (carrier : List R)
    (covered : ∀ a b, edge a b → b ∈ carrier) :
    (∃ rank, Ranked edge rank) ↔ Acyclic edge :=
  ⟨fun ⟨rank, h⟩ => ranking_excludes_cycles edge rank h,
    fun h => let ⟨rank, valid, _⟩ := acyclic_has_bounded_rank edge carrier covered h
             ⟨rank, valid⟩⟩

def TraceEdge {R : Type} (traces : List (List R)) (a b : R) : Prop :=
  ∃ trace ∈ traces, ∃ i : Nat, ∃ within : i + 1 < trace.length,
    trace[i]'(by omega) = a ∧ trace[i + 1] = b

theorem trace_family_rank_iff_acyclic {R : Type} (traces : List (List R)) :
    (∃ rank : R → Nat, ∀ trace ∈ traces, ∀ i : Nat, ∀ within : i + 1 < trace.length,
      rank (trace[i]'(by omega)) < rank trace[i + 1]) ↔
      Acyclic (TraceEdge traces) := by
  rw [← shared_rank_iff_acyclic (TraceEdge traces) traces.flatten]
  · constructor
    · rintro ⟨rank, increases⟩
      refine ⟨rank, ?_⟩
      rintro a b ⟨trace, mem, i, within, rfl, rfl⟩
      exact increases trace mem i within
    · rintro ⟨rank, increases⟩
      exact ⟨rank, fun trace mem i within =>
        increases _ _ ⟨trace, mem, i, within, rfl, rfl⟩⟩
  · rintro a b ⟨trace, mem, i, within, _, rfl⟩
    exact List.mem_flatten.mpr ⟨trace, mem, List.getElem_mem within⟩

theorem pairwise_rankings_can_fail_jointly :
    let x := fun a b : Fin 3 => a = 0 ∧ b = 1
    let y := fun a b : Fin 3 => a = 1 ∧ b = 2
    let z := fun a b : Fin 3 => a = 2 ∧ b = 0
    (∃ rank, Ranked (fun a b => x a b ∨ y a b) rank) ∧
    (∃ rank, Ranked (fun a b => y a b ∨ z a b) rank) ∧
    (∃ rank, Ranked (fun a b => z a b ∨ x a b) rank) ∧
    ¬ (∃ rank, Ranked (fun a b => x a b ∨ y a b ∨ z a b) rank) := by
  dsimp
  refine ⟨⟨fun a => a.val, ?_⟩, ⟨fun a => (a.val + 2) % 3, ?_⟩,
    ⟨fun a => (a.val + 1) % 3, ?_⟩, ?_⟩
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · rintro ⟨rank, ranked⟩
    have ab := ranked 0 1 (Or.inl ⟨rfl, rfl⟩)
    have bc := ranked 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have ca := ranked 2 0 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    omega

#print axioms ranking_excludes_cycles
#print axioms acyclic_chain_distinct
#print axioms acyclic_has_bounded_rank
#print axioms shared_rank_iff_acyclic
#print axioms trace_family_rank_iff_acyclic
#print axioms pairwise_rankings_can_fail_jointly

end SharedReportRanking
