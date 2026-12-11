import Aleph.«1.2.0.0.53.ProfilePreorderBridge»
import WitnessedDifference.BridgeObligationReductions
import FiniteToContinuum.DyadicDualThreads

namespace FiniteToContinuum.Owe10FiniteTerms

open OmegaCodex.ProfilePreorderAndGenerator (sheetToFin4 step4)
open WitnessedDifference.BridgeObligationReductions (step4Triv step4Sheet
  dyadic_projective_step_fiber_dichotomy_and_selection)
open DyadicDualThreads (Thread)

/-- The two residues above a fixed coarse reading. -/
def branch (N a : Nat) (upper : Bool) := if upper then a + N else a

/-- All slots refine the same coarse reading. The roles may share slots. -/
def JointRefinement {Role Slot : Type} (N a : Nat) (slot : Role → Slot)
    (request : Role → Bool) : Prop :=
  ∃ fine : Slot → Nat, (∀ i, fine i < 2 * N ∧ fine i % N = a) ∧
    ∀ r, fine (slot r) = branch N a (request r)

theorem joint_refinement_iff_board {Role Slot : Type} (N a : Nat)
    (positive : 0 < N) (below : a < N) (slot : Role → Slot) (request : Role → Bool) :
    JointRefinement N a slot request ↔
      ∃ bits : Slot → Bool, ∀ r, bits (slot r) = request r := by
  have choices := (dyadic_projective_step_fiber_dichotomy_and_selection
    N a a positive below (by omega)).1
  constructor
  · rintro ⟨fine, _, reads⟩
    refine ⟨fun i => decide (N ≤ fine i), fun r => ?_⟩
    change decide (N ≤ fine (slot r)) = request r
    rw [reads r]
    cases request r <;> simp [branch, Nat.not_le_of_gt below]
  · rintro ⟨bits, reads⟩
    refine ⟨fun i => branch N a (bits i), fun i => ?_, fun r => congrArg (branch N a) (reads r)⟩
    change branch N a (bits i) < 2 * N ∧ branch N a (bits i) % N = a
    cases bits i
    · exact ⟨choices.1, choices.2.2.2.1⟩
    · exact ⟨choices.2.1, choices.2.2.2.2⟩

/-- Three copies of 100 and the requested separate anchor at role 9. -/
def endpoints (anchor : Bool) (r : Fin 10) : Bool :=
  if r = 9 then anchor else decide (r.val % 3 = 0)

def overlapping (r : Fin 10) : Fin 10 :=
  ([0,1,2,1,2,3,2,3,4,9] : List (Fin 10))[r.val]'r.isLt

theorem split_with_separate_probes (N a : Nat) (positive : 0 < N) (below : a < N) :
    (∀ p, (step4Triv p).1 = !p.1 ∧ step4Triv (step4Triv p) = p) ∧
    (¬ ∃ read : Bool × Bool → Fin 4, ∀ p, read (step4Triv p) = step4 (read p)) ∧
    ∀ anchor, JointRefinement N a id (endpoints anchor) := by
  have returns (p : Bool × Bool) : step4Triv (step4Triv p) = p := by
    rcases p with ⟨b,s⟩
    cases b <;> rfl
  refine ⟨fun p => ⟨rfl, returns p⟩, ?_, fun anchor =>
    (joint_refinement_iff_board N a positive below id _).mpr ⟨endpoints anchor, fun _ => rfl⟩⟩
  rintro ⟨read, advances⟩
  let p := (false, false)
  have twice := advances (step4Triv p)
  rw [returns, advances p] at twice
  exact (show ∀ i : Fin 4, i ≠ step4 (step4 i) by decide) (read p) twice

private theorem overlapping_at : ∀ p t : Fin 3, overlapping ⟨3 * p.val + t.val, by omega⟩ =
    (⟨p.val + t.val, by omega⟩ : Fin 10) := by decide

theorem sheet_with_overlapping_probes (N a : Nat) (positive : 0 < N) (below : a < N) :
    (∀ p, sheetToFin4 (step4Sheet p) = step4 (sheetToFin4 p)) ∧
    (∀ p : Fin 3, ∀ anchor : Bool, ∃ bits : Fin 10 → Bool, bits 9 = anchor ∧
      ∀ t : Fin 3, bits (overlapping ⟨3 * p.val + t.val, by omega⟩) = decide (t = 0)) ∧
    ∀ anchor, ¬ JointRefinement N a overlapping (endpoints anchor) := by
  constructor
  · rintro ⟨b,s⟩
    cases b <;> cases s <;> rfl
  constructor
  · intro p anchor
    refine ⟨fun i => if i = 9 then anchor else decide (i.val = p.val), by simp, fun t => ?_⟩
    rw [overlapping_at p t]
    have outside : (⟨p.val + t.val, by omega⟩ : Fin 10) ≠ 9 := by
      intro eq
      have := congrArg Fin.val eq
      change p.val + t.val = 9 at this
      omega
    change (if (⟨p.val + t.val, by omega⟩ : Fin 10) = 9 then anchor else
      decide (p.val + t.val = p.val)) = decide (t = 0)
    rw [if_neg outside]
    apply decide_eq_decide.mpr
    constructor
    · intro equal
      exact Fin.ext (show t.val = 0 by omega)
    · rintro rfl
      rfl
  · intro anchor lifts
    obtain ⟨bits, reads⟩ := (joint_refinement_iff_board N a positive below _ _).mp lifts
    have zero : bits 1 = false := reads 1
    have one : bits 1 = true := reads 3
    exact Bool.noConfusion (zero.symm.trans one)

private theorem thread_ext {u v : Thread} (same : u.t = v.t) : u = v := by
  cases u
  cases v
  cases same
  rfl

/-- The set-level inverse-limit property of the existing, explicitly supplied
type of all compatible threads. Each compatible family has one coordinate map. -/
theorem thread_limit {X : Type u} (c : X → Nat → Nat)
    (bound : ∀ x n, c x n < 2 ^ n)
    (restricts : ∀ x n, c x (n+1) % 2 ^ n = c x n) :
    ∃ f : X → Thread, (∀ x n, (f x).t n = c x n) ∧
      ∀ g : X → Thread, (∀ x n, (g x).t n = c x n) → g = f := by
  refine ⟨fun x => ⟨c x, bound x, restricts x⟩, fun _ _ => rfl, ?_⟩
  intro g agrees
  exact funext fun x => thread_ext (funext (agrees x))

/-- Swapping the two quantifiers over an integer representative and its
levels fails even though every finite prefix has one representative. -/
theorem finite_prefixes_do_not_select_integer :
    (∀ n : Nat, ∃ m : Int, ∀ j, j ≤ n →
      m % (2 : Int)^j = (DyadicDualThreads.third j : Int)) ∧
    ¬ ∃ m : Int, ∀ j : Nat, m % (2 : Int)^j = (DyadicDualThreads.third j : Int) := by
  exact ⟨fun n => ⟨DyadicDualThreads.third n, DyadicDualThreads.third_prefix_is_natural n⟩,
    DyadicDualThreads.third_not_integer⟩

#print axioms joint_refinement_iff_board
#print axioms split_with_separate_probes
#print axioms sheet_with_overlapping_probes
#print axioms thread_limit
#print axioms finite_prefixes_do_not_select_integer

end FiniteToContinuum.Owe10FiniteTerms
