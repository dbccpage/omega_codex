import LeanGraph.Graph.Unified
import LeanGraph.Imports.Redundant
import LeanGraph.Graph.Query
import LeanGraph.Lean.Environment
import LeanGraph.Lean.WithImportModules

/-! Read-only extraction over an explicitly selected Lean environment. -/

open Lean
open LeanGraph.Unified

namespace GraphAuditProbe

private def namesJson (names : Array Name) : Json :=
  toJson ((names.qsort Name.lt).map Name.toString)

private def reference (env : Environment) (name : Name) : Json :=
  Json.mkObj [
    ("name", toJson name.toString),
    ("module", toJson ((env.moduleOf? name).map Name.toString))
  ]

private def references (env : Environment) (names : Array Name) : Json :=
  toJson ((names.qsort Name.lt).map (reference env))

private def moduleGraph (env : Environment) (modules : Array Name) (moduleName : Name) :
    Json := Id.run do
  let graph := buildModuleRawGraph env moduleName { withKernelAux := true }
  let entries := (graph.nodes.toArray.qsort Name.lt).map fun name =>
    Json.mkObj [
      ("name", toJson name.toString),
      ("signature", references env ((graph.signatureEdges.getD name #[]).map Prod.fst)),
      ("proof", references env (graph.proofEdges.getD name #[])),
      ("value", references env (graph.defEdges.getD name #[]))
    ]
  return Json.mkObj [
    ("module", toJson moduleName.toString),
    ("imports", namesJson (env.importsOf moduleName)),
    ("redundant_import_candidates",
      namesJson (env.findRedundantImports (env.importsOf moduleName)).toArray),
    ("affected_modules",
      toJson ((LeanGraph.Query.affectedModules env #[moduleName] modules.contains).map Name.toString)),
    ("declarations", toJson entries)
  ]

def writeAudit (path : System.FilePath) (modules : Array Name) : IO Unit :=
  Core.withImportModules modules do
    let env ← getEnv
    for moduleName in modules do
      unless (env.getModuleIdx? moduleName).isSome do
        throwError "module {moduleName} has not been imported"
    let result := toJson (modules.map (moduleGraph env modules))
    IO.FS.writeFile path (result.compress ++ "\n")

end GraphAuditProbe
