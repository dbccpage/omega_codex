module

public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.NormNum.Core

public meta section

register_option science.newerTactics : Bool := {
  defValue := false
  descr := "use norm_num, convert and grind as on Lean 4.34, even where Science isn't open" }

namespace Science.NewerTactics
open Lean Meta Elab Tactic Mathlib.Tactic Mathlib.Meta.NormNum

def onlyWhereNeeded : TacticM Unit := do
  let obj539 := [`Science, `Tests, `Cases, `CollectedCases, `Trunk].contains (← getMainModule).getRoot
  let isOpen := (← getCurrNamespace).getRoot == `Science ||
    (← getOpenDecls).any fun | .simple name _ => name.getRoot == `Science | _ => false
  let isAsked := science.newerTactics.get (← getOptions)
  unless version.minor < 34 && (obj539 || isOpen || isAsked) do throwUnsupportedSyntax

def normNumMethods (simprocs : Simp.SimprocsArray) : Simp.Methods where
  pre := Simp.preDefault simprocs >> tryNormNum
  post := Simp.postDefault simprocs >> tryNormNum (post := true)
  discharge? := Simp.dischargeGround

@[tactic Mathlib.Tactic.normNum, no_fallback]
def normNumWithSimprocs : Tactic := fun stx => withMainContext do
  onlyWhereNeeded
  let isOnly := !stx[2].isNone
  let { config, userConfig } ← elabSimpConfigCore stx[1]
  let theorems ← if isOnly then simpOnlyBuiltins.foldlM (·.addConst ·) {} else getSimpTheorems
  let simprocs ← if isOnly then pure {} else Simp.getSimprocs
  let { ctx, simprocs, .. } ←
    elabSimpArgs stx[3][0] (eraseLocal := false) (kind := .simp) (simprocs := #[simprocs])
      (← Simp.mkContext config #[theorems] (← getSimpCongrTheorems) (userConfig := userConfig))
  transformAtNondepPropLocation
    (fun e ctx => (·.1) <$> Simp.main e ctx (methods := normNumMethods simprocs)) "norm_num"
    (expandOptLocation stx[4]) (ifUnchanged := .silent) (mayCloseGoalFromHyp := true) ctx

@[tactic Mathlib.Tactic.convert, tactic Mathlib.Tactic.convertTo, no_fallback]
def convertClosingInstances : Tactic := fun stx => do
  onlyWhereNeeded
  if (stx[2].find? (·.getId.eraseMacroScopes == `preTransparency)).isSome then throwUnsupportedSyntax
  let option ← `(Parser.Tactic.optConfig| (preTransparency := .instances))
  evalTactic (stx.setArg 2 (Parser.Tactic.appendConfig option stx[2]))

end Science.NewerTactics
