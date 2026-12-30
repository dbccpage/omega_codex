import Lean
import Lean.Util.CollectLevelParams

/-! Positive observations from the corrected kernel. The caller supplies a permitted
    environment. The replay uses an empty environment and constant-free expressions. -/

open Lean

namespace Owe200.CorrectedHost

structure Binding where
  id : FVarId
  type : Expr
  value : Option Expr := none

private def inScope (levels : List Name) (ctx : LocalContext) (e : Expr) : Bool :=
  !e.hasMVar && !e.hasLooseBVars &&
    !e.hasAnyFVar (fun id => !ctx.contains id) &&
    (collectLevelParams {} e).params.all levels.contains

private def typehood (env : Environment) (ctx : LocalContext) (e : Expr) : Option Unit := do
  let type ← (Kernel.check env ctx e).toOption
  let normal ← (Kernel.whnf env ctx type).toOption
  guard normal.isSort

private def checksAt (env : Environment) (ctx : LocalContext) (e type : Expr) : Option Unit := do
  let inferred ← (Kernel.check env ctx e).toOption
  guard (← (Kernel.isDefEq env ctx inferred type).toOption)

/-- Rebuild the telescope in prefix order and check both endpoints at the given type.
    A negative observation alone gives no declarative inequality. -/
def observes (env : Environment) (levels : List Name) (bindings : List Binding)
    (lhs rhs type : Expr) : Bool := Option.isSome do
  guard levels.Nodup
  let mut ctx := LocalContext.empty
  for decl in bindings do
    guard (!ctx.contains decl.id && inScope levels ctx decl.type)
    typehood env ctx decl.type
    match decl.value with
    | none => ctx := ctx.mkLocalDecl decl.id decl.id.name decl.type
    | some value =>
      guard (inScope levels ctx value)
      checksAt env ctx value decl.type
      ctx := ctx.mkLetDecl decl.id decl.id.name decl.type value
  guard ([lhs, rhs, type].all (inScope levels ctx))
  typehood env ctx type
  checksAt env ctx lhs type
  checksAt env ctx rhs type
  guard (← (Kernel.isDefEq env ctx lhs rhs).toOption)

run_cmd do
  unless Lean.githash == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" do
    throwError "This replay requires the corrected Lean 4.33.1 release."
  let env ← mkEmptyEnvironment
  let u := mkLevelParam `u
  let v := mkLevelParam `v
  let sortU := mkSort u
  let aId : FVarId := ⟨`A⟩
  let xId : FVarId := ⟨`x⟩
  let a := mkFVar aId
  let x := mkFVar xId
  let ctx : List Binding := [⟨aId, sortU, none⟩, ⟨xId, a, none⟩]
  let idFn := mkLambda `y .default a (mkBVar 0)
  let fnType := mkForall `y .default a a
  let fId : FVarId := ⟨`f⟩
  let f := mkFVar fId
  let etaFn := mkLambda `y .default a (mkApp f (mkBVar 0))
  let hId : FVarId := ⟨`h⟩
  let zId : FVarId := ⟨`z⟩
  let leftLevel : Level := .imax u (.max .zero (.succ v))
  let rightLevel : Level := .max (.succ v) u
  let checks := [
    ("sort", observes env [`u] [] sortU sortU (mkSort (.succ u)), true),
    ("max commutativity", observes env [`u, `v] [] (mkSort (.max u v))
      (mkSort (.max v u)) (mkSort (.succ (.max u v))), true),
    ("imax reordering at the endpoints",
      Kernel.isDefEqGuarded env {} (mkSort leftLevel) (mkSort rightLevel), true),
    ("imax reordering right endpoint at the stated type",
      (checksAt env {} (mkSort rightLevel) (mkSort (.succ leftLevel))).isSome, false),
    ("typed imax reordering", observes env [`u, `v] [] (mkSort leftLevel)
      (mkSort rightLevel) (mkSort (.succ leftLevel)), false),
    ("different sorts", observes env [] [] (mkSort 0) (mkSort 1) (mkSort 1), false),
    ("beta", observes env [`u] ctx (mkApp idFn x) x a, true),
    ("eta", observes env [`u] (ctx ++ [⟨fId, fnType, none⟩]) etaFn f fnType, true),
    ("proof irrelevance", observes env [] [⟨aId, mkSort 0, none⟩, ⟨xId, a, none⟩,
      ⟨hId, a, none⟩] x (mkFVar hId) a, true),
    ("local definition", observes env [`u] (ctx ++ [⟨zId, a, some x⟩]) (mkFVar zId) x a, true),
    ("different data variables", observes env [`u] (ctx ++ [⟨zId, a, none⟩]) x (mkFVar zId) a, false),
    ("wrong assigned type", observes env [`u] ctx x x sortU, false),
    ("undeclared universe", observes env [] [] sortU sortU (mkSort (.succ u)), false),
    ("forward context reference", observes env [`u] ctx.reverse x x a, false),
    ("duplicate universe", observes env [`u, `u] ctx x x a, false),
    ("duplicate local", observes env [`u] (ctx ++ [⟨xId, a, none⟩]) x x a, false),
    ("unbound variable", observes env [`u] ctx (mkFVar zId) x a, false),
    ("wrong local value type", observes env [`u] (ctx ++ [⟨zId, a, some a⟩]) x x a, false)]
  for (label, actual, expected) in checks do
    unless actual == expected do
      throwError "{label} returned {actual}, expected {expected}"
    logInfo m!"{label} = {actual}"

end Owe200.CorrectedHost
