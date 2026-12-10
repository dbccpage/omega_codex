/-!
This file defines one-occasion memory conflict and a two-stage stratified
Liar. A `Bool` value is not equal to its negation.

AuthorityEffect: None.

Results hold on declared `Terms`: shared rows between the parties, the
recorded value at one input and `Terms.need` at that input.

DAG section: aleph:sec_13.

The file restates aleph_001.lean lines 10426-10510.
-/

namespace Aleph.MemoryConflict

structure Terms (H A : Type) where
  need : H → A

def RowHit {H A : Type} (T : Terms H A) (W : List H) (p : H × A) : Prop :=
  p.1 ∈ W ∧ p.2 = T.need p.1

def MemSound {H A : Type} (T : Terms H A) (W : List H) (mem : List (H × A)) : Prop :=
  ∀ p, p ∈ mem → RowHit T W p

/-- A stored row for `x` carries a value other than `a`. -/
def hasMemoryConflict {H A : Type} [DecidableEq H] [DecidableEq A] :
    List (H × A) → H → A → Bool
  | [], _, _ => false
  | m :: ms, x, a =>
    (decide (m.1 = x) && decide (m.2 ≠ a)) || hasMemoryConflict ms x a

/-- The conflict check yields a disagreeing row already in memory. -/
theorem hasMemoryConflict_spec {H A : Type} [DecidableEq H] [DecidableEq A] :
    ∀ {mem : List (H × A)} {x : H} {a : A},
      hasMemoryConflict mem x a = true → ∃ m ∈ mem, m.1 = x ∧ m.2 ≠ a
  | [], _, _, h => by cases h
  | m :: ms, x, a, h => by
    unfold hasMemoryConflict at h
    cases hhead : decide (m.1 = x) && decide (m.2 ≠ a)
    · rw [hhead, Bool.false_or] at h
      obtain ⟨m', hm', heq⟩ := hasMemoryConflict_spec h
      exact ⟨m', List.mem_cons_of_mem m hm', heq⟩
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hhead
      exact ⟨m, List.Mem.head ms, of_decide_eq_true h1, of_decide_eq_true h2⟩

/-- A conflicting extension lies outside `MemSound` for every declared `Terms`. -/
theorem memoryConflict_breaks_memSound {H A : Type} [DecidableEq H] [DecidableEq A]
    (T : Terms H A) (W : List H) (mem : List (H × A)) (x : H) (a : A)
    (hc : hasMemoryConflict mem x a = true) :
    ¬ MemSound T W ((x, a) :: mem) := by
  intro hsound
  obtain ⟨m, hmem, hmx, hne⟩ := hasMemoryConflict_spec hc
  have hhead : a = T.need x := (hsound (x, a) (List.Mem.head mem)).2
  have htail : m.2 = T.need m.1 :=
    (hsound m (List.mem_cons_of_mem (x, a) hmem)).2
  rw [hmx, ← hhead] at htail
  exact hne htail

/-- No `Bool` value is equal to its negation. -/
theorem no_bool_self_negation : ¬ ∃ b : Bool, b = !b := by
  rintro ⟨b, h⟩
  cases b <;> cases h

theorem no_self_negating_occasion {H : Type} (x : H) (f : H → Bool) :
    f x ≠ !(f x) :=
  fun h => no_bool_self_negation ⟨f x, h⟩

inductive PoolVerdict where
  | refused
  | resolved

structure PoolState where
  residual : List (Bool × Bool)

namespace PoolAleph

def start : PoolState where
  residual := []

end PoolAleph

/-- `false` is stage 0 and `true` is stage 1. -/
def liarStageNeed : Bool → Bool :=
  Bool.not

def poolLearn (need : Bool → Bool) (features : List (Bool → Bool))
    (pool : PoolState) (pair : Bool × Bool) : PoolState :=
  if features.isEmpty then
    { residual := pair :: pool.residual }
  else
    { residual := pool.residual.filter fun q => q.1 != need q.2 }

def poolVerdict (need : Bool → Bool) (features : List (Bool → Bool))
    (pool : PoolState) (pair : Bool × Bool) : PoolVerdict :=
  if (poolLearn need features pool pair).residual.isEmpty then
    .resolved
  else
    .refused

/-- An empty feature list refuses the stratified pair and keeps that residual. -/
theorem stratified_liar_refused :
    poolVerdict liarStageNeed [] PoolAleph.start (false, true) = .refused ∧
      (poolLearn liarStageNeed [] PoolAleph.start (false, true)).residual =
        [(false, true)] := by
  exact ⟨rfl, rfl⟩

end Aleph.MemoryConflict
