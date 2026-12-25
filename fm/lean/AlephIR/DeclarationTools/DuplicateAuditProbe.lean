module

public import Lean.CoreM
public meta import Lean
public meta import ImportGraph.Lean.Environment
public meta import Mathlib.Tactic.DuplicateDecls

import all Mathlib.Tactic.DuplicateDecls

/-! Scoped, machine-readable output from Mathlib's duplicate linter.
The import-all is intentional. The companion importer is a non-module so
Mathlib can inspect aliases in imported definitions. -/

open Lean Mathlib.Tactic.DuplicateDecls

namespace DuplicateAuditProbe

private meta def references (env : Environment) (names : Array Name) : Json :=
  toJson ((names.qsort Name.lt).map fun name => Json.mkObj [
    ("name", toJson name.toString),
    ("module", toJson ((env.getModuleFor? name).map Name.toString))
  ])

public meta def writeAudit (path : System.FilePath) (modules : Array Name) : CoreM Unit := do
  let env ← getEnv
  if env.header.isModule then
    throwError "declaration audit must run in a non-module importer"
  for moduleName in modules do
    unless (env.getModuleIdx? moduleName).isSome do
      throwError "module {moduleName} has not been imported"
  let mut groups : Array (String × Json) := #[]
  for (label, target) in #[("theorems", Target.theorems), ("instances", Target.instances),
      ("definitions", Target.defs)] do
    let clusters ← duplicateDeclarations target
    let selected := clusters.filter fun cluster =>
      cluster.any fun decl => (env.getModuleFor? decl).any modules.contains
    let ordered := (selected.map (·.qsort Name.lt)).qsort fun a b => Name.lt a[0]! b[0]!
    groups := groups.push (label, toJson (ordered.map (references env)))
  IO.FS.writeFile path ((Json.mkObj (("requested", toJson (modules.map Name.toString)) :: groups.toList)).compress ++ "\n")

end DuplicateAuditProbe
