module

public import Mathlib.Order.WithBot

public section

open Lean Elab Command in
local elab "if_missing " name:ident " => " command:command : command => do
  unless (← getEnv).contains name.getId do elabCommand command

private theorem le_coe_top_aux {α : Type*} [LE α] [OrderTop α] (x : WithTop α) :
    x ≤ ((⊤ : α) : WithTop α) ↔ x ≠ ⊤ := by
  cases x <;> simp

if_missing WithTop.le_coe_top =>
  @[simp] theorem WithTop.le_coe_top {α : Type*} [LE α] [OrderTop α] {x : WithTop α} :
      x ≤ ((⊤ : α) : WithTop α) ↔ x ≠ ⊤ :=
    le_coe_top_aux x
