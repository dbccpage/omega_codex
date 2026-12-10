/-!
This file defines recall from the list an agent holds and the reply drawn from that list.
AuthorityEffect: None.
The terms these results hold on are a correction map `Terms.need`, a listing of occasions,
and the report on the agent's sheet.
DAG section: aleph:sec_9.
It restates aleph_001.lean lines 9363-9713.
The slice kept here is the recall, the reply, and memory-soundness of the empty list at the start.
-/

namespace Aleph.ANA002.Memory.Recall

variable {H A : Type}

/-- The report the agent holds: a list of feature bits at each occasion. -/
structure Sheet (H : Type) where
  report : H → List Bool

/-- The sheet at the start: every occasion reports the empty list of bits. -/
def Sheet.bare : Sheet H :=
  ⟨fun _ => []⟩

/-- The agent, with the list of occasions it has met, each paired with a correction. -/
structure Agent (H A : Type) where
  self : Sheet H
  memory : List (H × A)

/-- The agent at the start: the bare sheet and an empty memory list. -/
def Agent.start : Agent H A :=
  ⟨Sheet.bare, []⟩

/-- The first entry in `mem` whose report matches the report of `x`. -/
def recall (σ : Sheet H) (mem : List (H × A)) (x : H) : Option (H × A) :=
  mem.find? (fun m => decide (σ.report m.1 = σ.report x))

/-- The reply is the correction on the recalled entry of the list the agent holds.
`none` is the case where that list has no matching report. -/
def reply (s : Agent H A) (x : H) : Option A :=
  (recall s.self s.memory x).map Prod.snd

/-- A recalled entry lies in the held list and has the same report as the occasion. -/
theorem recall_spec {σ : Sheet H} {mem : List (H × A)} {x : H} {m : H × A}
    (h : recall σ mem x = some m) : m ∈ mem ∧ σ.report m.1 = σ.report x :=
  ⟨List.mem_of_find?_eq_some h,
    of_decide_eq_true
      (List.find?_some (p := fun m : H × A => decide (σ.report m.1 = σ.report x)) h)⟩

/-- No entry of the held list has the same report when recall returns `none`. -/
theorem recall_none {σ : Sheet H} {mem : List (H × A)} {x : H}
    (h : recall σ mem x = none) : ∀ m ∈ mem, σ.report m.1 ≠ σ.report x := by
  intro m hm he
  unfold recall at h
  rw [List.find?_eq_none] at h
  exact h m hm (decide_eq_true he)

/-- A reply is the correction of some entry in the list the agent holds, with the same report. -/
theorem reply_from_memory {s : Agent H A} {x : H} {a : A} (h : reply s x = some a) :
    ∃ m ∈ s.memory, m.2 = a ∧ s.self.report m.1 = s.self.report x := by
  unfold reply at h
  cases hr : recall s.self s.memory x with
  | none =>
    rw [hr] at h
    cases h
  | some m =>
    rw [hr] at h
    obtain ⟨hm, hrep⟩ := recall_spec hr
    exact ⟨m, hm, Option.some.inj h, hrep⟩

/-- An occasion stored in the held list is not answered with `none`. -/
theorem reply_ne_none_of_mem {s : Agent H A} {x : H} {a : A} (h : (x, a) ∈ s.memory) :
    reply s x ≠ none := by
  intro hn
  unfold reply at hn
  cases hr : recall s.self s.memory x with
  | none => exact recall_none hr (x, a) h rfl
  | some _ =>
    rw [hr] at hn
    cases hn

/-- At the start the held list is empty, so the reply is `none`. -/
theorem reply_start (x : H) : reply (Agent.start : Agent H A) x = none :=
  rfl

/-- The correction map a memory entry is checked against. -/
structure Terms (H A : Type) where
  need : H → A

/-- Each memory entry lies on the listing and carries that occasion's correction. -/
def MemSound (T : Terms H A) (W : List H) (mem : List (H × A)) : Prop :=
  ∀ m ∈ mem, m.1 ∈ W ∧ m.2 = T.need m.1

/-- The empty memory at the start is sound for any correction map and any listing. -/
theorem memSound_start (T : Terms H A) (W : List H) :
    MemSound T W (Agent.start : Agent H A).memory :=
  fun _ h => nomatch h

end Aleph.ANA002.Memory.Recall
