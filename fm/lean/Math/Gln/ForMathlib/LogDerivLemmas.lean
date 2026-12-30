module

public import Mathlib.Analysis.Calculus.LogDeriv

public section

open Lean Elab Command in
local elab "if_missing " name:ident " => " command:command : command => do
  unless (← getEnv).contains name.getId do elabCommand command

if_missing logDeriv_fun_mul => alias logDeriv_fun_mul := logDeriv_mul
if_missing logDeriv_fun_prod => alias logDeriv_fun_prod := logDeriv_prod
