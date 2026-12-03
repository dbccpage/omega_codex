-- The driver imports Lean and the selected compiled module before this file.
open Lean Meta Elab

namespace OmegaCodex.LeanMath

private def node (kind : String) (fields : List (String × Json) := []) : Json :=
  Json.mkObj (("kind", toJson kind) :: fields)

private def checkNat (expr : Expr) : MetaM Unit := do
  unless ← isDefEq (← inferType expr) (mkConst ``Nat) do
    throwError "expected a Nat expression, got {expr}"

private def checkedNatLiteral? (expr : Expr) : MetaM (Option Nat) := do
  let some n ← getNatValue? expr | return none
  -- OfNat's index is syntax. A local instance can give that index another value.
  unless ← isDefEq expr (mkNatLit n) do
    throwError "nonstandard Nat numeral at {expr}"
  return some n

private partial def compileExpr (input : Option Expr) (owner : Name) (step : Bool)
    (expr : Expr) : MetaM Json := do
  let expr := expr.consumeMData
  checkNat expr
  if input == some expr then return node "input"
  if let some n ← checkedNatLiteral? expr then
    return node "literal" [("value", toJson n)]
  let fn := expr.getAppFn
  let args := expr.getAppArgs
  let .const name _ := fn | throwError "unsupported Nat expression {expr}"
  let op := match name with
    | ``Nat.add | ``HAdd.hAdd => some ("add", ``Nat.add)
    | ``Nat.mul | ``HMul.hMul => some ("mul", ``Nat.mul)
    | ``Nat.pow | ``HPow.hPow => some ("pow", ``Nat.pow)
    | _ => none
  if let some (tag, canonical) := op then
    unless args.size >= 2 do throwError "arithmetic application needs two operands"
    let a := args[args.size - 2]!
    let b := args.back!
    unless ← isDefEq expr (mkApp2 (mkConst canonical) a b) do
      throwError "nonstandard Nat arithmetic at {expr}"
    return node tag [("left", ← compileExpr input owner step a), ("right", ← compileExpr input owner step b)]
  if name == ``Nat.succ && args.size == 1 then
    return node "add" [("left", ← compileExpr input owner step args[0]!),
      ("right", node "literal" [("value", toJson (1 : Nat))])]
  if args.size == 1 then
    if name == owner then
      unless step && input == some args[0]! do throwError "only recursion on the immediate predecessor is supported"
      return node "previous"
    let .defnInfo dependency ← getConstInfo name | throwError "unsupported reference {name}"
    unless dependency.safety == .safe && (← isDefEq dependency.type (← mkArrow (mkConst ``Nat) (mkConst ``Nat))) do
      throwError "{name} must be a safe Nat → Nat definition"
    return node "call" [("name", toJson name.toString), ("arg", ← compileExpr input owner step args[0]!)]
  throwError "unsupported Nat expression {expr}"

private def compileEquation (owner eqn : Name) : MetaM (String × Json) := do
  let info ← getConstInfo eqn
  forallTelescope info.type fun binders body => do
    let some (carrier, lhs, rhs) := body.eq? | throwError "expected an equality for {eqn}"
    let args := lhs.getAppArgs
    unless carrier.isConstOf ``Nat && lhs.getAppFn.isConstOf owner && args.size == 1 do
      throwError "equation {eqn} has an unsupported left side"
    unless ← isDefEq lhs rhs do throwError "Lean did not reduce the two sides of {eqn} to the same expression"
    let arg := args[0]!
    if binders.isEmpty && (← checkedNatLiteral? arg) == some 0 then
      return ("base", ← compileExpr none owner false rhs)
    if binders.size == 1 then
      checkNat binders[0]!
      if arg == binders[0]! then
        return ("body", ← compileExpr (some binders[0]!) owner false rhs)
      if arg == mkApp (mkConst ``Nat.succ) binders[0]! then
        return ("step", ← compileExpr (some binders[0]!) owner true rhs)
    throwError "equation {eqn} is neither a single definition nor a zero/successor equation"

def exportDefinition (name moduleName : Name) : MetaM Json := do
  let env ← getEnv
  let some moduleIndex := env.getModuleIdx? moduleName | throwError "missing module {moduleName}"
  unless env.getModuleIdxFor? name == some moduleIndex do
    throwError "{name} is not a definition owned by {moduleName}"
  let .defnInfo info ← getConstInfo name | throwError "{name} is not a definition"
  unless info.safety == .safe && (← isDefEq info.type (← mkArrow (mkConst ``Nat) (mkConst ``Nat))) do
    throwError "{name} must be a safe Nat → Nat definition"
  if (Compiler.getImplementedBy? env name).isSome || (getExternAttrData? env name).isSome then
    throwError "{name} has another runtime implementation"
  let some eqns ← getEqnsFor? name | throwError "no compiled equations for {name}"
  let fragments ← eqns.mapM (compileEquation name)
  let kinds := fragments.map Prod.fst
  unless kinds == #["body"] || kinds == #["base", "step"] do
    throwError "unsupported equation list for {name}"
  let axioms ← Lean.collectAxioms name
  unless axioms.isEmpty do throwError "executable definition {name} depends on axioms {axioms}"
  return Json.mkObj [
    ("name", toJson name.toString),
    ("type", toJson (← ppExpr info.type).pretty),
    ("axioms", toJson (axioms.map toString)),
    ("equations", toJson (eqns.map toString)),
    ("bodies", Json.mkObj fragments.toList)]

end OmegaCodex.LeanMath
