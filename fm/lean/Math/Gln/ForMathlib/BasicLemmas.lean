module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Gln.ForMathlib.Compatibility02.Tactics
public import Gln.ForMathlib.WithTopLemmas

public section

open Lean Elab Command in
local elab "if_missing " name:ident " => " command:command : command => do
  unless (← getEnv).contains name.getId do elabCommand command

if_missing ite_eq_left => alias ite_eq_left := if_pos
if_missing ite_eq_right => alias ite_eq_right := if_neg
if_missing dite_eq_left => alias dite_eq_left := dif_pos
if_missing dite_eq_right => alias dite_eq_right := dif_neg
if_missing ite_eq_left_of_eq_true => alias ite_eq_left_of_eq_true := ite_cond_eq_true
if_missing ite_eq_right_of_eq_false => alias ite_eq_right_of_eq_false := ite_cond_eq_false
if_missing Finset.one_le_prod₀ => alias Finset.one_le_prod₀ := Finset.one_le_prod
if_missing Finset.prod_le_one₀ => alias Finset.prod_le_one₀ := Finset.prod_le_one
if_missing Finset.prod_le_prod₀ => alias Finset.prod_le_prod₀ := Finset.prod_le_prod
if_missing Finset.prod_le_prod_of_subset_of_le_one₀ =>
  alias Finset.prod_le_prod_of_subset_of_le_one₀ := Finset.prod_le_prod_of_subset_of_le_one
if_missing Finset.prod_le_prod_of_subset_of_one_le₀ =>
  alias Finset.prod_le_prod_of_subset_of_one_le₀ := Finset.prod_le_prod_of_subset_of_one_le
if_missing Finset.prod_lt_prod₀ => alias Finset.prod_lt_prod₀ := Finset.prod_lt_prod
if_missing Finset.prod_lt_prod_of_nonempty₀ =>
  alias Finset.prod_lt_prod_of_nonempty₀ := Finset.prod_lt_prod_of_nonempty
