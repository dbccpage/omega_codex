import Aleph.«0.1.3.1.0.GrammarMinimum»

/-!
# Comparing prices across candidate languages

AuthorityEffect: None.

An encoding of successful old operations supplies a feasible new operation.
A lower bound uses expansion in the opposite direction and compares what the
two languages charge. In the Genesis L grammar, a unary-install macro executes
the original two items. Counting the macro as one instruction gives minimum
one. Charging its expansion restores minimum two.
-/

set_option autoImplicit false

namespace Aleph.MinimumTransfer

open ExtensionMinimum

theorem forward_upper {OldOp OldResult NewOp NewResult Cost : Type}
    {old : Task OldOp OldResult} {new : Task NewOp NewResult}
    {oldPrice : OldOp → Cost} {newPrice : NewOp → Cost} {order : CostOrder Cost}
    {value : Cost} (minimum : Attained old order oldPrice value)
    (encode : OldOp → NewOp) (works : ∀ op, old.Feasible op → new.Feasible (encode op))
    (charge : ∀ op, order.le (newPrice (encode op)) (oldPrice op)) :
    ∃ op, new.Feasible op ∧ order.le (newPrice op) value := by
  refine ⟨encode minimum.operation, works _ ?_, ?_⟩
  · exact ⟨minimum.result, minimum.applied, minimum.preserved, minimum.discharged⟩
  · exact Eq.mp (congrArg (order.le (newPrice (encode minimum.operation))) minimum.paid)
      (charge minimum.operation)

theorem reverse_lower {OldOp OldResult NewOp NewResult Cost : Type}
    {old : Task OldOp OldResult} {new : Task NewOp NewResult}
    {oldPrice : OldOp → Cost} {newPrice : NewOp → Cost} {order : CostOrder Cost}
    {value : Cost} (bound : LowerBound old order oldPrice value)
    (expand : NewOp → OldOp) (works : ∀ op, new.Feasible op → old.Feasible (expand op))
    (charge : ∀ op, new.Feasible op → order.le (oldPrice (expand op)) (newPrice op)) :
    LowerBound new order newPrice value :=
  fun op feasible => order.trans (bound (expand op) (works op feasible)) (charge op feasible)

theorem infimum_excludes_attainment {Op Result Cost : Type}
    {task : Task Op Result} {order : CostOrder Cost}
    {price : Op → Cost} {limit value : Cost} (infimum : InfimumOnly task order price limit) :
    ¬ Nonempty (Attained task order price value) := by
  rintro ⟨minimum⟩
  have works : task.Feasible minimum.operation :=
    ⟨minimum.result, minimum.applied, minimum.preserved, minimum.discharged⟩
  apply infimum.2.2
  refine ⟨minimum.operation, works, ?_, infimum.2.1.1 _ works⟩
  rw [minimum.paid]
  exact infimum.2.1.2 value minimum.lower

theorem infeasible_excludes_infimum {Op Result Cost : Type}
    {task : Task Op Result} {order : CostOrder Cost}
    {price : Op → Cost} {value : Cost} (empty : task.Infeasible) :
    ¬ InfimumOnly task order price value :=
  fun infimum => let ⟨op, works⟩ := infimum.1; empty op works

theorem infeasible_excludes_attainment {Op Result Cost : Type}
    {task : Task Op Result} {order : CostOrder Cost}
    {price : Op → Cost} {value : Cost} (empty : task.Infeasible) :
    ¬ Nonempty (Attained task order price value) := by
  rintro ⟨minimum⟩
  exact empty _ ⟨minimum.result, minimum.applied, minimum.preserved, minimum.discharged⟩

namespace Precision

/-- The result keeps the old bit and registers a positive calibration level.
The enabled predicate lists the permitted settings. -/
def calibration (retained : Bool) (enabled : Nat → Prop) : Task Nat (Bool × Nat) where
  applies n out := enabled n ∧ out = (retained, n + 1)
  preserves out := out.1 = retained
  discharges out := 0 < out.2

theorem enabled_iff (retained : Bool) (enabled : Nat → Prop) (n : Nat) :
    (calibration retained enabled).Feasible n ↔ enabled n := by
  constructor
  · rintro ⟨_, ⟨allowed, _⟩, _, _⟩
    exact allowed
  · exact fun allowed => ⟨(retained, n + 1), ⟨allowed, rfl⟩, rfl, Nat.zero_lt_succ _⟩

/-- A higher finite precision has less residual cost. The limit is below all
finite residual costs. No finite setting is assigned that limit. -/
def residualLE : Option Nat → Option Nat → Prop
  | none, _ => True
  | some _, none => False
  | some i, some j => j ≤ i

def residualOrder : CostOrder (Option Nat) where
  le := residualLE
  refl c := by cases c with | none => trivial | some i => exact Nat.le_refl i
  trans := by
    intro a b c h₁ h₂
    cases a with
    | none => trivial
    | some i =>
      cases b with
      | none => exact False.elim h₁
      | some j =>
        cases c with
        | none => exact False.elim h₂
        | some k => exact Nat.le_trans h₂ h₁

theorem enabled_infimum (retained : Bool) :
    InfimumOnly (calibration retained (fun _ => True)) residualOrder some none := by
  have works (n : Nat) := (enabled_iff retained (fun _ => True) n).2 trivial
  refine ⟨⟨0, works 0⟩, ⟨fun _ _ => trivial, ?_⟩, ?_⟩
  · intro candidate lower
    cases candidate with
    | none => trivial
    | some n => exact False.elim (Nat.not_succ_le_self n (lower (n + 1) (works _)))
  · rintro ⟨_, _, impossible, _⟩
    exact impossible

theorem disabled_empty (retained : Bool) :
    (calibration retained (fun _ => False)).Infeasible :=
  fun n works => (enabled_iff retained (fun _ => False) n).1 works

end Precision

open Derivation GrammarMinimum

inductive Macro where
  | items (delta : List Item)
  | installUnary

def Macro.expand : Macro → List Item
  | .items delta => delta
  | .installUnary => deltaU0

def macroTask : Task Macro Regime where
  applies m s := (task R2L 0 1).applies m.expand s
  preserves := (task R2L 0 1).preserves
  discharges := (task R2L 0 1).discharges

def instructionPrice : Macro → Nat
  | .items delta => delta.length
  | .installUnary => 1

def expansionPrice (m : Macro) : Nat := m.expand.length

theorem native_upper :
    ∃ m, macroTask.Feasible m ∧ instructionPrice m ≤ 2 :=
  forward_upper L_item_minimum Macro.items (fun _ works => works) (fun _ => Nat.le_refl _)

def macro_instruction_minimum : Attained macroTask natCost instructionPrice 1 where
  operation := .installUnary
  result := L_item_minimum.result
  applied := L_item_minimum.applied
  preserved := L_item_minimum.preserved
  discharged := L_item_minimum.discharged
  paid := rfl
  lower := by
    intro m works
    cases m with
    | installUnary => exact Nat.le_refl _
    | items delta => exact Nat.le_trans (by decide : 1 ≤ 2) (L_item_minimum.lower delta works)

def macro_expansion_minimum : Attained macroTask natCost expansionPrice 2 where
  operation := .installUnary
  result := L_item_minimum.result
  applied := L_item_minimum.applied
  preserved := L_item_minimum.preserved
  discharged := L_item_minimum.discharged
  paid := rfl
  lower := reverse_lower L_item_minimum.lower Macro.expand (fun _ works => works)
    (fun _ _ => Nat.le_refl _)

theorem unit_charged_macro_breaks_old_bound : ¬ LowerBound macroTask natCost instructionPrice 2 := by
  intro bound
  have absurd : 2 ≤ 1 := bound .installUnary
    ⟨L_item_minimum.result, L_item_minimum.applied, L_item_minimum.preserved, L_item_minimum.discharged⟩
  omega

#print axioms forward_upper
#print axioms reverse_lower
#print axioms infimum_excludes_attainment
#print axioms infeasible_excludes_infimum
#print axioms infeasible_excludes_attainment
#print axioms Precision.enabled_iff
#print axioms Precision.enabled_infimum
#print axioms Precision.disabled_empty
#print axioms native_upper
#print axioms macro_instruction_minimum
#print axioms macro_expansion_minimum
#print axioms unit_charged_macro_breaks_old_bound

end Aleph.MinimumTransfer
