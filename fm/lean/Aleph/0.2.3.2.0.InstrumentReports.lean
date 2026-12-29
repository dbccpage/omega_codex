import Aleph.«0.1.3.0.0.ExtensionMinimum»
import Aleph.«0.0.0.0.5.Refinement»

/-!
# Instrument reports as fixed query plans

AuthorityEffect: None.

A fixed list of instrument choices queries an admitted device. The original report
is retained. A decoder is an obligation on the resulting record. Neither the
planner nor the execution function takes a demand value as an input.
-/

set_option autoImplicit false

namespace Aleph.InstrumentReports

open Obstruction Refinement ExtensionMinimum

universe u v w z t
variable {X : Type u} {R : Type v} {I : Type w} {A : Type z} {Q : Type t}

def acquire (read : I → X → A) (plan : List I) (x : X) : List A :=
  plan.map (fun i => read i x)

def record (base : X → R) (read : I → X → A) (plan : List I) (x : X) : R × List A :=
  (base x, acquire read plan x)

theorem retained (base : X → R) (read : I → X → A) (plan : List I) (x : X) :
    (record base read plan x).1 = base x := rfl

def task (base : X → R) (read : I → X → A) (need : X → Q) :
    Task (List I) (X → R × List A) where
  applies plan result := result = record base read plan
  preserves result := ∀ x, (result x).1 = base x
  discharges result := Factors result need

theorem feasible_iff (base : X → R) (read : I → X → A) (need : X → Q) (plan : List I) :
    (task base read need).Feasible plan ↔ Factors (record base read plan) need := by
  constructor
  · rintro ⟨_, rfl, _, decoder⟩
    exact decoder
  · intro decoder
    exact ⟨_, rfl, retained base read plan, decoder⟩

/-- Every successful acquisition must distinguish the original pair in its acquired answers. -/
theorem answers_separate {base : X → R} {read : I → X → A} {need : X → Q}
    {plan : List I} {a b : X} (h : O base need a b)
    (decoded : Factors (record base read plan) need) :
    acquire read plan a ≠ acquire read plan b :=
  Refinement.added_coordinate_must_separate h (acquire read plan) decoded

theorem one_query_lower {base : X → R} (read : I → X → A) {need : X → Q} {a b : X}
    (h : O base need a b) : LowerBound (task base read need) natCost List.length 1 := by
  intro plan feasible
  cases plan with
  | nil =>
    exact False.elim (answers_separate h ((feasible_iff _ _ _ _).mp feasible) rfl)
  | cons i rest => exact Nat.succ_le_succ (Nat.zero_le _)

#print axioms retained
#print axioms feasible_iff
#print axioms answers_separate
#print axioms one_query_lower

end Aleph.InstrumentReports
